From Coq Require Import Uint63.
From HumaDut Require Import HumaCircuit.
From Huma Require Import HumaDutInitialOrderCore.
Import OrderCore OrderSlice.
Lemma ordered_6 :
  stream registers cells_part384 boot = Some boot /\
  stream check cells_part384 (tree 72%uint63) = Some (tree 73%uint63).
Proof. apply comb_ok. vm_compute. reflexivity. Qed.
