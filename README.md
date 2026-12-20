# nox

**N**arra **Ox**ide (also evoking NOx): language server, linter (`nox-lint`), and formatter (`nox-fmt`) for [Narra](https://github.com/lxsmnsyc/narra) (`.nra`), written in Rust with native type checking, incremental package caching (`nox-db`), and concurrent request handling.

Provides diagnostics (including `nox-lint` rules), formatting, range formatting, import sorting, hover, go to definition, references, document symbols, folding and selection ranges, semantic tokens, completion, signature help, inlay hints, quick-fix code actions, and rename.

## Usage

Install it with `cargo install --path crates/nox --locked`, then configure [zed-narra](https://github.com/mzwing/zed-narra) in Zed's `settings.json`:

```json
{
  "lsp": {
    "narrac": {
      "binary": { "path": "nox", "arguments": [] },
      "initialization_options": {
        "checkOnSave": true,
        "nativeDiagnostics": true,
        "narracPath": "narrac"
      }
    }
  },
  "languages": {
    "Narra": {
      "code_actions_on_save": {
        "source.fixAll.nox": true,
        "source.organizeImports.nox": true
      }
    }
  }
}
```

Native type checking (emitting compiler diagnostics with `source: "narrac"`), linting (`source: "nox"`), and formatting run in-process by default (`lint` and `fmt` keys in `initialization_options` or `settings` under `"nox"`, `"narra"`, or `"narrac"` can override them; set `nativeDiagnostics` to `false` to fall back to `narrac` via `checkOnSave`). Project defaults are read from `nox.toml` or `.nox.toml` (`[lint]` and `[fmt]`), falling back to `narra-lint.toml` (`.narra-lint.toml`), `narra-fmt.toml` (`.narra-fmt.toml`), or `[lint]` / `[fmt]` in `narra.toml`.

You can also run the server, linter, and formatter from the CLI:

```sh
nox [--lsp] [--serial] [--full] [--trace]
nox lsp [--serial] [--full] [--trace]
nox lint [--fix] [--fix-suggestions] [--fix-dangerously] [--json] [-c <config>] [--quiet] [--max-warnings <N>] [--no-type-aware] [paths...]
nox fmt [--check] [--write] [--stdin] [-c <config>] [paths...]
```

## Development

```sh
devenv shell                        # enter the dev shell
cargo test --workspace --locked     # run unit and golden tests
cargo bench -p nox-bench            # compare latency with narrac lsp
lint                                # format and lint
```

## Credits

- [Narra](https://github.com/lxsmnsyc/narra)
- [typescript-go](https://github.com/microsoft/typescript-go)
- [Oxc](https://github.com/oxc-project/oxc)
- [tsrs](https://github.com/oxc-project/tsrs)

## License

[MIT](LICENSE)
