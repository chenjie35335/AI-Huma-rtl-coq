From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic.

From Huma Require Import HumaDutStqFastTypeQBStdBus.

Module B165 := StqFastTypeQBStdBus.

From Huma Require Import HumaDutStqDataIssue HumaDutStqDataSelect HumaDutStqDataMerge
 HumaDutStqFastGate.

From Huma Require Import HumaDutNpcDeepLdIqStdIdle HumaDutCsrIrq HumaDutReadRoute.
Module NpcDeepLdIqStdPressure.
Import NpcDeepLdIqStdIdle StqDataSelect StqFastGate LoadLogic.
Theorem excluded init env s j a i :
 DutTrace.legal init env s (S j) -> (6<=i<9)%nat ->
 StqDataMerge.hit (fst(s(S j))) a (feed i)=false.
Proof.
 intros L B. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 set (st:=fst(s(S j))) in *.
 apply not_true_iff_false. intro Hit. apply andb_prop in Hit as [Hit _].
 assert (T:i=6%nat \/ i=7%nat \/ i=8%nat) by lia. destruct T as [->|[->| ->]].
 - pose proof (clean _ _ _ _ s2 L ltac:(unfold StqDataIssue.supported;cbn [In];auto)) as F.
   change (word st 236589=0) in F.
   pose proof (CsrIrq.land _ _ H 34875 297 672 53123 236589 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 53123 296 112 ltac:(vm_compute;auto)) (tap_bit _ _ H 236589 849 617 ltac:(vm_compute;auto))) as X.
   change (flag st 34875=true) in Hit. rewrite (ReadRoute.bit_value _ _ _ _ X) in Hit.
   apply andb_prop in Hit as [_ Hit]. unfold flag in Hit. rewrite F in Hit. discriminate.
 - pose proof (clean _ _ _ _ s1 L ltac:(unfold StqDataIssue.supported;cbn [In];auto)) as F.
   change (word st 236531=0) in F.
   pose proof (CsrIrq.land _ _ H 34874 297 536 53102 236531 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 53102 296 111 ltac:(vm_compute;auto)) (tap_bit _ _ H 236531 849 559 ltac:(vm_compute;auto))) as X.
   change (flag st 34874=true) in Hit. rewrite (ReadRoute.bit_value _ _ _ _ X) in Hit.
   apply andb_prop in Hit as [_ Hit]. unfold flag in Hit. rewrite F in Hit. discriminate.
 - pose proof (clean _ _ _ _ s0 L ltac:(unfold StqDataIssue.supported;cbn [In];auto)) as F.
   change (word st 236502=0) in F.
   pose proof (CsrIrq.land _ _ H 34872 297 400 53081 236502 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 53081 296 110 ltac:(vm_compute;auto)) (tap_bit _ _ H 236502 849 530 ltac:(vm_compute;auto))) as X.
   change (flag st 34872=true) in Hit. rewrite (ReadRoute.bit_value _ _ _ _ X) in Hit.
   apply andb_prop in Hit as [_ Hit]. unfold flag in Hit. rewrite F in Hit. discriminate.
Qed.
End NpcDeepLdIqStdPressure.
