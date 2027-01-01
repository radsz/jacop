predicate jacop_assignment(array[int] of var int: f,
                           array[int] of var int: invf,
			   int: index_f, int: index_invf);

predicate fzn_inverse(array[int] of var int: f,
                  array[int] of var int: invf) =
    % the minimum of an empty index set is undefined; inverse([], []) holds, as in the standard
    % decomposition, and one empty array leaves the values of the other without an index
    if length(f) = 0 \/ length(invf) = 0 then
      length(f) = length(invf)
    else
      jacop_assignment(f, invf, min(index_set(f)), min(index_set(invf)))
    endif;
