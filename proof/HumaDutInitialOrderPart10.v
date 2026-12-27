From Coq Require Import Uint63.
From HumaDut Require Import HumaCircuit.
From Huma Require Import HumaDutInitialOrderCore.
Import OrderCore OrderSlice.
Lemma ordered_10 :
  stream registers cells_part640 boot = Some boot /\
  stream check cells_part640 (tree 76%uint63) = Some (tree 77%uint63).
Proof. apply comb_ok. vm_compute. reflexivity. Qed.
