predicate jacop_maximum_arg_bool(array[int] of var bool: x, var int: i, int: offset);

predicate fzn_maximum_arg_bool(array[int] of var bool: x, var int: i) =
  jacop_maximum_arg_bool(x,i,min(index_set(x)));



% reified and half-reified uses: the index of the first maximum is a function of x, so it is
% constrained at the root and only its equality with i is reified
predicate fzn_maximum_arg_bool_reif(array[int] of var bool: x, var int: i, var bool: b) =
  if length(x) = 0 then
    not b
  else
    let {
      var min(index_set(x))..max(index_set(x)): j;
      constraint jacop_maximum_arg_bool(x, j, min(index_set(x)));
    } in (b <-> i = j)
  endif;
