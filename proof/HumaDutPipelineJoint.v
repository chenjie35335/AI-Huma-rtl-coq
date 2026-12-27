From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.

#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBus HumaDutLoadCore HumaDutWbRob HumaDutWbRobRetained
 HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu HumaDutStqFastTypeQBHeldLong
 HumaDutStqFastTypeQBHeldBefore HumaDutStqFastTypeQBHeldIntact HumaDutStqFastTypeQBHeldDest
 HumaDutStqFastTypeQBHeldOneIssue HumaDutStqFastTypeQBHeldAll HumaDutGprIqLayout HumaDutNpcDeepLdIqReturn HumaDutNpcDeepLdIqRelease HumaDutStqFastTypeQBHeldIntSafe HumaDutFrontRetired HumaDutCsrPathRowIssue HumaDutCsrPathRowLaunch HumaDutMatchDecodeBus
 HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBHeldDelivery HumaDutReadZero.
From Huma Require Import HumaDutStqFastTypeQBHeldAccount HumaDutStqFastTypeQBHeldOnceOrigin
 HumaDutStqFastTypeQBHeldOnceSlot HumaDutStqFastTypeQBHeldOnceFunded HumaDutStateNextProducer
 HumaDutStqFastTypeQBHeldOnceWindow HumaDutStqFastTypeQBHeldOnceEdge HumaDutStqFastTypeQBHeldRespond.
Module PipelineJoint.
Import Bus LoadLogic WbRobRetained StqFastTypeQBHeldIntact StqFastTypeQBHeldRelay
 StqFastTypeQBHeldSelectAlu StqFastTypeQBHeldOneIssue.
Import NpcDeepLdIqReturn.
Definition local (s:nat->IFF) j :=
 forall q n u,(0<q<=j)%nat -> (n<128)%nat -> (u<6)%nat ->
    WbRob.enabled (fst(s q)) (win u)=true -> WbRob.rob_idx (fst(s q)) (win u)=Z.of_nat n ->
    NpcDeepLdIqReturn.origin s q n u.
Lemma earlier s j p : local s j -> (p<=j)%nat -> local s p.
Proof. intros G P q n u Q. apply G;lia. Qed.
Lemma plain s j p : StqFastTypeQPlain.no_atomic s j -> (p<=j)%nat -> StqFastTypeQPlain.no_atomic s p.
Proof. intros G P q m Q. apply G;lia. Qed.
Lemma safe init env s k n u :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k ->
 (0<k)%nat -> (n<128)%nat -> (u<6)%nat -> flag (fst(s k)) (CsrPathRowLaunch.emit u)=true ->
 CsrPathRowIssue.tag (fst(s k)) u=Z.of_nat n -> StqFastTypeQBHeldBefore.safe s k n u.
Proof.
 intros L B K N U E X. exact (StqFastTypeQBHeldIntSafe.safe _ _ _ _ _ _ L K N U E X B
    (FrontRetired.pending _ _ _ _ L B)).
Qed.
Theorem sufficient init env s j :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j -> local s j ->
 NpcDeepLdIqReturn.local env s j.
Proof.
 intros L B A. split;[|exact A]. intros k n u K N U E Y P.
 exact (safe init env s k n u (prefix _ _ _ _ k L ltac:(lia)) (plain s j k B ltac:(lia))
   (proj1 K) N U E Y).
Qed.
Definition live (s:nat->IFF) j :=
 local s j /\ StqFastTypeQPlain.no_atomic s j /\ flag (fst(s j)) PhysicalGuard.running=true.
Theorem fresh init env s k n u :
 DutTrace.legal init env s k -> live s k -> (0<k)%nat -> (n<128)%nat -> (u<6)%nat ->
 flag (fst(s k)) (CsrPathRowLaunch.emit u)=true -> CsrPathRowIssue.tag (fst(s k)) u=Z.of_nat n ->
 CsrPathRowIssue.fresh s k u.
Proof.
 intros L (A&B&R) K N U E Y.
 exact (proj1 (NpcDeepLdIqReturn.intact _ _ _ _ L B (sufficient _ _ _ _ L B A) k n u
   ltac:(lia) N U E Y (StqFastTypeQBHeldBefore.power _ _ _ _ L R)
   (fun _=>safe _ _ _ _ _ _ L B K N U E Y))).
Qed.
Definition held s j n u := local s j /\ StqFastTypeQPlain.no_atomic s j /\
 forall k,prior s j n u k -> handled s j n u k.
Theorem recent init env s j n u :
 DutTrace.legal init env s j -> held s j n u -> (u<6)%nat ->
 StqFastTypeQBHeldRelay.recent s j n u.
Proof.
 intros L (A&B&D) U k P. specialize (D k P). destruct P as (K&E&Y&_&_&R).
 pose proof (bitSlice_bounds 19 26 (word (fst(s k)) (GprIqLayout.arg u))) as W.
 change (0<=CsrPathRowIssue.tag (fst(s k)) u<128) in W.
 assert (N:(n<128)%nat) by lia.
 pose proof (StqFastTypeQBHeldBefore.power init env s k (prefix _ _ _ _ k L ltac:(lia)) (R k ltac:(lia))) as H.
 destruct (NpcDeepLdIqReturn.intact _ _ _ _ L B (sufficient _ _ _ _ L B A) k n u
   ltac:(lia) N U E Y H ltac:(intros;lia)) as (F&V&T).
 exact (conj F (extend init env s j n u k L N K V (D V T))).
Qed.
Import StqFastTypeQBHeldAccount StqFastTypeQBHeldOnceOrigin StqFastTypeQBHeldOnceSlot
 StqFastTypeQBHeldOnceEdge StqFastTypeQBHeldOnceWindow StateNextProducer.
Theorem delivery init env s j a :
 DutTrace.legal init env s j -> responses s j -> StqFastTypeQBHeldAccount.delivery s j a.
Proof.
 intros L G n w l r [M [V N]] A.
 destruct (lookup _ _ _ M) as (u&U&->&W).
 destruct (StqFastTypeQBHeldDelivery.enabled _ _ _ _ _ L V) as [J B].
 assert (Z:WbRob.rob_idx (fst(s j)) (win u)=Z.of_nat n).
 { subst n. symmetry. apply Z2Nat.id. exact (proj1 (bitSlice_bounds 101 108 (word (fst(s j)) (ReadZero.id (WbRob.packet (win u)))))). }
 destruct (at_port _ _ G j u n ltac:(lia) U B Z) as (k&[(_&_&_&R) T]&Em).
 exists k,u. exact (conj W (conj Em (conj (eq_trans T A) R))).
Qed.
Definition pending env s k a t :=
 PipelineJoint.local s t /\ (seed s k a \/ startup env s k a) /\ quiet s k t a /\
 (forall p,(Nat.pred k<=p<t)%nat -> waiting (fst(s p)) a /\ memory (fst(s p)) a) /\
 (forall p n,(Nat.pred k<=p<=S k /\ p<t)%nat -> has (fst(s k)) a n ->
  forall z,~mem_result (fst(s p)) n a z).
Theorem reduce init env s k a t :
 DutTrace.legal init env s t -> StqFastTypeQPlain.no_atomic s t -> a<>0 ->
 pending env s k a t -> source env s k a t.
Proof.
 intros L N Z (H&A&Q&W&F). apply (StqFastTypeQBHeldRespond.reduce _ _ _ _ _ _ L Z).
 pose proof (proj1 (NpcDeepLdIqReturn.maintained _ _ _ _ L N (sufficient _ _ _ _ L N H))) as G.
 refine (conj A (conj Q (conj _ F))). intros p P.
 exact (conj (delivery _ _ _ _ _ (prefix _ _ _ _ p L ltac:(lia)) (fun q n u Q=>G q n u ltac:(lia))) (W p P)).
Qed.
End PipelineJoint.
