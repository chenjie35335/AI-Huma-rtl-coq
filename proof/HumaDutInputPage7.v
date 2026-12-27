From Coq Require Import List.
From HumaDut Require Import HumaCircuit.
From Huma Require Import HumaDutInputRange.
Lemma range_chunk7 : forallb (within_page internal_key) chunk7 = true.
Proof. vm_compute. reflexivity. Qed.
