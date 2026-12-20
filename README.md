# nox

**N**arra **Ox**ide (also evoking NOx): language server, linter, and formatter for [Narra](https://github.com/lxsmnsyc/narra) (`.nra`), written in Rust.

## Usage

Install from [Releases](https://github.com/mzwing/nox/releases) (or preview artifacts from [Build](https://github.com/mzwing/nox/actions/workflows/build.yml?query=branch%3Amaster)), with Nix (`nix profile add github:mzwing/nox` or `overlays.default`), or with nightly Rust:

```sh
cargo +nightly install --git https://github.com/mzwing/nox nox --locked
```

Point any LSP client at `nox` (or `nox lsp`) over stdio, or run the linter and formatter from the CLI:

```sh
nox [lsp]                     # start the language server over stdio
nox lint [--fix] [paths...]   # lint .nra files
nox fmt [--check] [paths...]  # format .nra files
```

Pass `--help` to any command for all options. Project configuration is read from `nox.toml` (or `.nox.toml`), falling back to `[lint]` and `[fmt]` in `narra.toml`.

## Benchmarks

Measured on Apple M4 Pro against Narra's `selfhost` compiler ([`sessions/narra.txt`](crates/nox-bench/sessions/narra.txt)):

| Metric | `narrac lsp` | `nox` |
| --- | ---: | ---: |
| Cold start → diagnostics | 2.90 s | 205 ms |
| Warm restart → diagnostics | 2.76 s | 35 ms |
| First go to definition | 4.17 s | 185 ms |
| Repeated hover / definition / references (p50) | 1.93–2.21 s | 0.05–0.06 ms |
| Body edit → diagnostics (p50) | 1.70 s | 38 ms |
| Signature edit → diagnostics (p50) | 1.65 s | 40 ms |
| Peak RSS | 421.7 MiB | 244.7 MiB |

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
