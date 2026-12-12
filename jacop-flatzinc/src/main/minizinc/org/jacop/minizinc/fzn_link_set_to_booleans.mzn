predicate jacop_link_set_to_booleans(var set of int: s, array[int] of var bool: b, int: offset);

predicate fzn_link_set_to_booleans(var set of int: s, array[int] of var bool: b) =
  % the minimum of an empty index set is undefined; with no Boolean the standard decomposition
  % (a forall over index_set(b)) holds
  if length(b) = 0 then
    true
  elseif min(index_set(b)) < 0 then
    forall(i in index_set(b)) ( b[i] <-> i in s )
  else
    jacop_link_set_to_booleans(s,b,min(index_set(b)))
  endif
  ;
