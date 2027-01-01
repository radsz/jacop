% JaCoP posts this predicate as a global constraint that has no reified form: used in a
% reified or negated context, MiniZinc stops with "... is used in a reified context but no
% reified version is available".
predicate jacop_gcc(array [int] of var int: x, array [int] of var int: c, int: index);

% c[i] counts the value i; for an empty c (min(index_set(c)) undefined) x takes no value
predicate GCC(array [int] of var int: x, array [int] of var int: c) =
   jacop_gcc(x, c, if length(c) = 0 then 1 else min(index_set(c)) endif);
