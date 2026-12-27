From Coq Require Import Uint63.
From HumaDut Require Import HumaCircuit.
From Huma Require Import HumaDutInitialOrderCore.
Import OrderCore OrderSlice.
Lemma ordered_3 :
  stream registers cells_part192 boot = Some boot /\
  stream check cells_part192 (tree 69%uint63) = Some (tree 70%uint63).
Proof. apply comb_ok. vm_compute. reflexivity. Qed.
