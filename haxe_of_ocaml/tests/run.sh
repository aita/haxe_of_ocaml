#!/bin/bash
# Differential test: each program must print the same as when OCaml compiles it (ocamlopt; stdout,
# and the exit status), compiled by haxe_of_ocaml for each target.
#   TARGETS="interp js python jvm php lua neko hl cpp" ./run.sh [file.ml...]
# jvm needs the hxjava haxelib, cpp hxcpp, lua the Lua libraries of Haxe's Lua target (lrexlib-pcre2,
# luautf8, luv, hx-lua-simdjson); hl runs $HL. php gets an unlimited stack (freeing deep data
# recurses in PHP).
set -u
cd "$(dirname "$0")"
COMPILER="${HAXE_OF_OCAML:-../../haxe_of_ocaml.exe}"
TARGETS="${TARGETS:-interp js python}"
OUT=$(mktemp -d)
fail=0
for f in ${@:-*.ml}; do
  mkdir -p "$OUT/ref"; cp "$f" "$OUT/ref/"
  (cd "$OUT/ref" && ${OCAMLOPT:-ocamlopt} -w -a "$f" -o ../ref.exe) || { echo "FAIL $f (ocamlopt)"; fail=1; continue; }
  ref=$(ulimit -s unlimited; "$OUT/ref.exe" 2>/dev/null; echo "exit $?")
  for t in $TARGETS; do
    got="(no output)"
    case $t in
      interp) got=$("$COMPILER" "$f" --interp 2>/dev/null; echo "exit $?") ;;
      js) "$COMPILER" "$f" --js "$OUT/p.js" 2>/dev/null && got=$(node "$OUT/p.js" 2>/dev/null; echo "exit $?") ;;
      python) "$COMPILER" "$f" --python "$OUT/p.py" 2>/dev/null && got=$(python3 "$OUT/p.py" 2>/dev/null; echo "exit $?") ;;
      jvm) "$COMPILER" "$f" --jvm "$OUT/p.jar" >/dev/null 2>&1 && got=$(java -Xss16m -jar "$OUT/p.jar" 2>/dev/null; echo "exit $?") ;;
      lua) "$COMPILER" "$f" --lua "$OUT/p.lua" 2>/dev/null && got=$(lua5.4 "$OUT/p.lua" 2>/dev/null; echo "exit $?") ;;
      hl) "$COMPILER" "$f" --hl "$OUT/p.hl" 2>/dev/null && got=$("${HL:-hl}" "$OUT/p.hl" 2>/dev/null; echo "exit $?") ;;
      cpp) rm -rf "$OUT/cpp"; "$COMPILER" "$f" --cpp "$OUT/cpp" -D HXCPP_QUIET >/dev/null 2>&1 &&
        got=$("$OUT/cpp/$(ls "$OUT/cpp" | grep -v '\.' | grep -vx 'include\|obj\|src')" 2>/dev/null; echo "exit $?") ;;
      neko) "$COMPILER" "$f" --neko "$OUT/p.n" 2>/dev/null && got=$(neko "$OUT/p.n" 2>/dev/null; echo "exit $?") ;;
      php) rm -rf "$OUT/php"; "$COMPILER" "$f" --php "$OUT/php" 2>/dev/null && got=$(ulimit -s unlimited; php "$OUT/php/index.php" 2>/dev/null; echo "exit $?") ;;
    esac
    if [ "$got" = "$ref" ]; then echo "ok   $f ($t)"
    else
      echo "FAIL $f ($t)"; fail=1
      echo "$ref" > "$OUT/expected"; echo "$got" > "$OUT/got"; diff "$OUT/expected" "$OUT/got" | head -${DIFFLINES:-10}
    fi
  done
done
rm -rf "$OUT"
exit $fail
