From Coq Require Import List.
From HumaDut Require Import HumaCircuit.
From Huma Require Import HumaDutDecode.

Lemma pages_3_decode : forallb valid_page chunk3 = true.
Proof. vm_compute. reflexivity. Qed.
