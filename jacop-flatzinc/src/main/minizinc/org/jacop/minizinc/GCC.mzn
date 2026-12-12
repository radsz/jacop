% JaCoP posts this predicate as a global constraint that has no reified form: used in a
% reified or negated context, MiniZinc stops with "... is used in a reified context but no
% reified version is available".
predicate jacop_gcc(array [int] of var int: x, array [int] of var int: c, int: index);

predicate GCC(array [int] of var int: x, array [int] of var int: c) =
   jacop_gcc(x, c, min(index_set(c)));
