From Coq Require Import List.
From HumaDut Require Import HumaCircuit.
From Huma Require Import HumaDutInputRange.
Lemma range_chunk3 : forallb (within_page internal_key) chunk3 = true.
Proof. vm_compute. reflexivity. Qed.
