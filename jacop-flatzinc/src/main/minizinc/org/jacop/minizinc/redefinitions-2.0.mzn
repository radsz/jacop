% This file contains redefinitions of standard builtins that can be overridden
% by solvers.

predicate bool_clause_reif(array[int] of var bool: as,
                           array[int] of var bool: bs,
                           var bool: b);

predicate array_int_maximum(var int: m, array[int] of var int: x) =
       jacop_maximum(m, x);

predicate array_float_maximum(var float: m, array[int] of var float: x) =
    jacop_float_maximum(x, m);

predicate array_int_minimum(var int: m, array[int] of var int: x) =
     jacop_minimum(m, x);

predicate array_float_minimum(var float: m, array[int] of var float: x) =
    jacop_float_minimum(x, m);

predicate jacop_float_minimum(array[int] of var float: x, var float: m);

predicate jacop_minimum(var int: m, array[int] of var int: x);

predicate jacop_maximum(var int: m, array[int] of var int: x);

predicate jacop_float_maximum(array[int] of var float: x, var float: m);


% reified and half-reified uses (b -> maximum(m, x)): the extremum of x is a function of x, so it
% is constrained at the root and only its equality with m is reified (the extremum of an empty
% array is undefined, so the constraint is false)
predicate array_int_maximum_reif(var int: m, array[int] of var int: x, var bool: b) =
    if length(x) = 0 then
      not b
    else
      let { var int: e; constraint jacop_maximum(e, x); } in (b <-> m = e)
    endif;

predicate array_float_maximum_reif(var float: m, array[int] of var float: x, var bool: b) =
    if length(x) = 0 then
      not b
    else
      let { var float: e; constraint jacop_float_maximum(x, e); } in (b <-> m = e)
    endif;

predicate array_int_minimum_reif(var int: m, array[int] of var int: x, var bool: b) =
    if length(x) = 0 then
      not b
    else
      let { var int: e; constraint jacop_minimum(e, x); } in (b <-> m = e)
    endif;

predicate array_float_minimum_reif(var float: m, array[int] of var float: x, var bool: b) =
    if length(x) = 0 then
      not b
    else
      let { var float: e; constraint jacop_float_minimum(x, e); } in (b <-> m = e)
    endif;
