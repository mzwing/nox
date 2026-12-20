//! Strongly connected components for `narrac query recursion`, ported from `tools/querygraph.nra`

struct Search {
    order: Vec<i32>,
    low: Vec<i32>,
    on_stack: Vec<bool>,
    stack: Vec<usize>,
    frames: Vec<(usize, usize)>,
    counter: i32,
    components: Vec<Vec<usize>>,
}

impl Search {
    fn start_node(&mut self, node: usize) {
        self.order[node] = self.counter;
        self.low[node] = self.counter;
        self.counter += 1;
        self.stack.push(node);
        self.on_stack[node] = true;
        self.frames.push((node, 0));
    }

    fn finish_node(&mut self, node: usize) {
        if self.low[node] != self.order[node] {
            return;
        }
        let mut component = Vec::new();
        while let Some(member) = self.stack.pop() {
            self.on_stack[member] = false;
            component.push(member);
            if member == node {
                break;
            }
        }
        self.components.push(component);
    }
}

/// Returns every strongly connected component that forms a cycle (size > 1 or self-loop)
#[must_use]
pub(crate) fn find_cycles(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let count = edges.len();
    let mut search = Search {
        order: vec![-1; count],
        low: vec![0; count],
        on_stack: vec![false; count],
        stack: Vec::new(),
        frames: Vec::new(),
        counter: 0,
        components: Vec::new(),
    };

    for root in 0..count {
        if search.order[root] >= 0 {
            continue;
        }
        search.start_node(root);
        while let Some(&(node, edge)) = search.frames.last() {
            if edge < edges[node].len() {
                if let Some(top) = search.frames.last_mut() {
                    top.1 = edge + 1;
                }
                let next = edges[node][edge];
                if search.order[next] < 0 {
                    search.start_node(next);
                } else if search.on_stack[next] && search.order[next] < search.low[node] {
                    search.low[node] = search.order[next];
                }
                continue;
            }
            search.frames.pop();
            if let Some(&(parent, _)) = search.frames.last()
                && search.low[node] < search.low[parent]
            {
                search.low[parent] = search.low[node];
            }
            search.finish_node(node);
        }
    }

    search
        .components
        .into_iter()
        .filter(|component| component.len() > 1 || edges[component[0]].contains(&component[0]))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::find_cycles;

    #[test]
    fn finds_mutual_and_self_cycles() {
        let edges = vec![vec![1], vec![0, 2], vec![2], vec![]];
        let mut cycles = find_cycles(&edges);
        for cycle in &mut cycles {
            cycle.sort_unstable();
        }
        cycles.sort();
        assert_eq!(cycles, vec![vec![0, 1], vec![2]], "mutual and self loops");
    }
}
