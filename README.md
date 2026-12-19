# haxe_of_ocaml: an OCaml compiler built on Haxe

haxe_of_ocaml compiles OCaml 5.3 programs to the targets of Haxe: JavaScript, Python, the JVM, PHP,
Lua, C++, HashLink, Neko, and Haxe's own interpreter. It is Haxe's compiler with an OCaml
frontend linked in: the OCaml compiler's own front end (`compiler-libs`) parses and types the
program and turns it into Lambda; haxe_of_ocaml turns Lambda into HXIR, Haxe's intermediate
representation, and Haxe's backends do the rest.

```
make haxe_of_ocaml                                   # builds ./haxe_of_ocaml.exe
./haxe_of_ocaml.exe prog.ml --interp                 # run it in Haxe's interpreter
./haxe_of_ocaml.exe prog.ml --js prog.js             # node prog.js
./haxe_of_ocaml.exe prog.ml --python prog.py         # python3 prog.py
./haxe_of_ocaml.exe prog.ml --jvm prog.jar           # java -jar prog.jar (needs the hxjava haxelib)
./haxe_of_ocaml.exe prog.ml --php out                # php out/index.php
./haxe_of_ocaml.exe prog.ml --lua prog.lua           # lua5.4 prog.lua (with the Lua libraries of Haxe's Lua target)
./haxe_of_ocaml.exe prog.ml --cpp out                # out/Prog (needs the hxcpp haxelib)
./haxe_of_ocaml.exe prog.ml --hl prog.hl             # hl prog.hl
./haxe_of_ocaml.exe prog.ml --neko prog.n            # neko prog.n
```

Any other Haxe option works as usual (`-D`, `--dce`, ...). The runtime, in Haxe, is compiled for the
target in hand from `haxe_of_ocaml/runtime/`, next to the binary; `HAXE_OF_OCAML_RUNTIME` names another place.

## What works

All of the language, since the front end is OCaml's own, and the standard library, compiled from its
sources as the program needs it:

- Recursion as deep as memory allows, whatever the target's stack (below).
- Exceptions, and effects: deep and shallow handlers, one-shot continuations.
- The C primitives the standard library uses, written in Haxe (`haxe_of_ocaml/runtime/ocamlrt/Prims.hx`): files
  (Node's `fs` on JS, `sys` elsewhere), Marshal in OCaml's format, Bigarray, Digest (MD5,
  BLAKE2b), the ocamllex and ocamlyacc engines, Random's LXM, `Float.fma`.

What has no counterpart is stubbed or missing:

- `int` is 63 bits, as in native OCaml, on Python, PHP, Lua, JVM, C++ and HashLink; on JS, Neko
  and the interpreter, which have no 64-bit integer, it is 32 bits, as in js_of_ocaml
  (`Sys.int_size` tells). The runtime's type for it is `firrt.OInt`: Haxe's `Int` where that is
  64 bits or the int 32, `haxe.Int64` (a native 64-bit integer) on JVM, C++ and HashLink, where an
  `int64` is then boxed. `nativeint` is 32 bits everywhere.
- The GC collects nothing weak (weak pointers stay set) and its statistics are zeros.
- There is one domain and no threads.
- Marshal cannot write closures.
- On JS an integral float reads as an int, so Marshal and `Hashtbl.hash` see `1.0` as `1`. On C++
  an integral float between -1 and 255 does (hxcpp boxes it as an int), and `-0.` is `0.`.
- PHP frees deeply nested data recursively: run it with an unlimited stack (`ulimit -s unlimited`).

## Layout

This repository is a fork of [Haxe](https://github.com/HaxeFoundation/haxe). Most of it is Haxe as
it is: what haxe_of_ocaml adds is in `haxe_of_ocaml/`, and the compiler calls it through
`src/compiler/hxirHooks.ml`.

| Directory (in `haxe_of_ocaml/`) | |
| --- | --- |
| `frontend/` | `ocaml2hxir.ml`: Lambda to Fir; `register.ml`: registers the `.ml` frontend with Haxe |
| `fir/` | Fir, a functional IR, and its translation to HXIR with deep recursion (library `firkit`) |
| `hxir/` | HXIR in the compiler: loading an HXIR module as typed modules (`--hxir`), writing typed modules as one (`--hxir-out`) |
| `hxirkit/` | building HXIR modules (no dependency on the compiler) |
| `runtime/` | the runtime in Haxe: `hxir/` for HXIR's, `firrt/` for Fir's trampoline, `ocamlrt/` for the primitives and effects |
| `bin/` | the binary: Haxe's own driver with the frontend linked in |
| `tests/` | differential tests against `ocamlopt` |

The compiler finds the frontend through `HxirLoader.frontends` (`hxir/hxirLoader.ml`): a `.ml`
file on the command line is read by it, and the runtime is added to the class path. compiler-libs has modules of
the same names as Haxe's (Lexer, Parser, Path, ...), which is why Haxe's library is wrapped
(`src/dune`; its modules are `Haxe.Lexer` etc. outside it).

## Fir

A small untyped functional IR (`haxe_of_ocaml/fir/fir.ml`) close to Lambda: values are uniform (ints, floats,
strings, `haxe.io.Bytes`, blocks as `Array<Dynamic>` with the tag first, closures). `haxe_of_ocaml/fir/firGen.ml`
turns it into an HXIR module where the stack is never deeper than a bound:

- An expression without calls becomes a plain expression. The rest is in continuation-passing style:
  each statement returns the next step, and the trampoline (`haxe_of_ocaml/runtime/firrt/Fir.hx`, `Fir.run`) takes
  the steps in turn. Calls count the stack's depth, and past a limit go back to the trampoline.
- A try pushes its handler on the runtime's stack; an exception goes up to the trampoline, which
  gives it to the handler on top.
- Performing an effect (`haxe_of_ocaml/runtime/ocamlrt/Effects.hx`) takes the continuation and the handlers pushed
  since its handler began; resuming puts them back.
- The top level runs once: its variables are globals and its continuations static functions.

## Tests

`haxe_of_ocaml/tests/run.sh` compiles each test with `ocamlopt` and with haxe_of_ocaml, and compares their output
and exit status; `deep.ml` recurses a million calls deep.

```
TARGETS="interp js python jvm php lua neko hl cpp" haxe_of_ocaml/tests/run.sh
```

## License

haxe_of_ocaml is built from Haxe and links OCaml's `compiler-libs`; the parts from Haxe keep Haxe's
licenses: the compiler is under the GNU General Public License version 2 or any later version, the
standard library under the MIT license. See [LICENSE](LICENSE).

For Haxe itself, see [haxe.org](https://haxe.org) and [extra/BUILDING.md](extra/BUILDING.md).
