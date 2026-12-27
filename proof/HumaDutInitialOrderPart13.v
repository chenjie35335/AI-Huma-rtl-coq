From Coq Require Import Uint63.
From HumaDut Require Import HumaCircuit.
From Huma Require Import HumaDutInitialOrderCore.
Import OrderCore OrderSlice.
Lemma ordered_13 :
  stream registers cells_part832 boot = Some (tree 66%uint63) /\
  stream check cells_part832 (tree 79%uint63) = Some (tree 80%uint63).
Proof. apply sound. vm_compute. reflexivity. Qed.
