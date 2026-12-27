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

From Huma Require Import HumaDutStqFastTypeAmoBus.

Module B165 := StqFastTypeAmoBus.

From Huma Require Import HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutStqStaStage HumaDutStqDataMerge HumaDutStqFastGate.
From Huma Require Import HumaDutNpcDeepLdIqStaIdle HumaDutCsrIrq HumaDutReadRoute.
Module NpcDeepLdIqStaPressure.
Import NpcDeepLdIqStaIdle StqStaStage StqFastGate LoadLogic.
Theorem excluded init env s j a i :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> (9<=i<12)%nat ->
 StqDataMerge.hit (fst(s(S j))) a (feed i)=false.
Proof.
 intros L N B. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 set (st:=fst(s(S j))) in *.
 apply not_true_iff_false. intro Hit. apply andb_prop in Hit as [Hit _].
 assert (T:i=9%nat \/ i=10%nat \/ i=11%nat) by lia. destruct T as [->|[->| ->]].
 - pose proof (clean _ _ _ _ p2 L N ltac:(unfold StqStaStage.member_port;cbn [In];auto)) as F.
   change (word st 236473=0) in F.
   pose proof (CsrIrq.land _ _ H 34871 297 333 53061 236473 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 53061 296 109 ltac:(vm_compute;auto)) (tap_bit _ _ H 236473 849 501 ltac:(vm_compute;auto))) as X.
   change (flag st 34871=true) in Hit. rewrite (ReadRoute.bit_value _ _ _ _ X) in Hit.
   apply andb_prop in Hit as [_ Hit]. unfold flag in Hit. rewrite F in Hit. discriminate.
 - pose proof (clean _ _ _ _ p1 L N ltac:(unfold StqStaStage.member_port;cbn [In];auto)) as F.
   change (word st 236444=0) in F.
   pose proof (CsrIrq.land _ _ H 34870 297 266 53041 236444 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 53041 296 108 ltac:(vm_compute;auto)) (tap_bit _ _ H 236444 849 472 ltac:(vm_compute;auto))) as X.
   change (flag st 34870=true) in Hit. rewrite (ReadRoute.bit_value _ _ _ _ X) in Hit.
   apply andb_prop in Hit as [_ Hit]. unfold flag in Hit. rewrite F in Hit. discriminate.
 - pose proof (clean _ _ _ _ p0 L N ltac:(unfold StqStaStage.member_port;cbn [In];auto)) as F.
   change (word st 236415=0) in F.
   pose proof (CsrIrq.land _ _ H 34869 297 199 53021 236415 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 53021 296 107 ltac:(vm_compute;auto)) (tap_bit _ _ H 236415 849 443 ltac:(vm_compute;auto))) as X.
   change (flag st 34869=true) in Hit. rewrite (ReadRoute.bit_value _ _ _ _ X) in Hit.
   apply andb_prop in Hit as [_ Hit]. unfold flag in Hit. rewrite F in Hit. discriminate.
Qed.
End NpcDeepLdIqStaPressure.
