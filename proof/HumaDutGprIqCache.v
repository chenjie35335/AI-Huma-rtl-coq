From Coq Require Import List ZArith Bool.
From Huma Require Import HumaDutGprIqMask HumaDutResultCheck HumaDutWbRobMask HumaDutGprPermitPins.
Import ListNotations GprIqMask.
Module GprIqCache.
Lemma congruent m ps src g xs :
  check (WbRobMask.cache ps) src g xs = check (ResultCheck.cache m) src g xs.
Proof.
  induction xs as [|h tl IH];cbn [check];[reflexivity|].
  rewrite IH. destruct tl;
  unfold GprPermitFast.proper_b,GprPermitFast.drives_b,GprPermitFast.shape_b;
  now rewrite !WbRobMask.cache_ok,!ResultCheck.cache_ok.
Qed.
Lemma sound m ps src (gate:nat->gates) (route:nat->list hop) ns :
  (let f:=ResultCheck.cache m in forallb (fun i=>check f src (gate i) (route i)) ns)=true ->
  (let f:=WbRobMask.cache ps in forallb (fun i=>check f src (gate i) (route i)) ns)=true.
Proof.
  cbv zeta. induction ns; cbn [forallb];[trivial|].
  rewrite (congruent m ps),!andb_true_iff. intros [H B]. split;auto.
Qed.
End GprIqCache.
