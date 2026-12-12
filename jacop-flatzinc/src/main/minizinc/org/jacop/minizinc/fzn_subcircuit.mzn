predicate jacop_subcircuit(array[int] of var int: x);

predicate fzn_subcircuit(array[int] of var int: x) = 
  % the minimum of an empty index set is undefined; subcircuit([]) holds, as in the standard library
  if length(x) = 0 then
    true
  elseif min(index_set(x)) = 1 then
    jacop_subcircuit(x)
  else
    jacop_subcircuit([x[i] - min(index_set(x)) + 1 | i in index_set(x)])
  endif;
