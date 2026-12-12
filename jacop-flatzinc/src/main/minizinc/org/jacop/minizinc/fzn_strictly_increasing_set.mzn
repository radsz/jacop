%-----------------------------------------------------------------------------%
% Requires that the array 'x' is in strictly increasing order. The standard predicate
% takes min(index_set(x)), which is undefined (false) for an empty array,
% while an empty array is in order.
%-----------------------------------------------------------------------------%
predicate fzn_strictly_increasing_set(array[int] of var set of int: x) =
    forall (i in index_set(x) where i > min(index_set(x))) (x[i - 1] < x[i]);
