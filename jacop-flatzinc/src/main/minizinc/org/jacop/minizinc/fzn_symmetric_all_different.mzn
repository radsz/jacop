% inverse(xs, xs) already makes xs all different; JaCoP posts it as SymmetricAlldifferent
include "fzn_inverse.mzn";
predicate fzn_symmetric_all_different(array[int] of var int: xs) =
    % the minimum of an empty index set is undefined, and symmetric_all_different([]) holds
    if length(xs) = 0 then
      true
    else
      jacop_assignment(xs, xs, min(index_set(xs)), min(index_set(xs)))
    endif;
