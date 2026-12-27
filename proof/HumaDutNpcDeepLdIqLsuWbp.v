From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

Import LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutRobFlags.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutExLoadQueue HumaDutNpcDeepLdKeep.
From Huma Require Import HumaDutNpcDeepLdMask.
From Huma Require Import HumaDutNpcDeepLdEligible.

From Huma Require Import HumaDutNpcDeepLdDirect.
From Huma Require Import HumaDutNpcDeepLdEval HumaDutNpcBankCheck.
From Huma Require Import HumaDutExLoadBank HumaDutNpcDeepLdIqLsuDirect HumaDutNpcDeepLdIqLsuClean
 HumaDutNpcDeepLdIqLsuCapture HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdIqLsuDataPins
 HumaDutNpcDeepLdResponse.
Module NpcDeepLdIqLsuWbp.
Import ReadZero NpcDeepLdEval NpcBankCheck NpcDeepLdMask NpcDeepLdResponse NpcDeepLdEligible.
Lemma excluded d st q:observed d st -> 0<=q<64 -> NpcDeepLdKeep.state st q<>9 ->
 Z.testbit (ArbBus.val st direct) q=false.
Proof.
 intros H Q Y9.
 pose proof checked as X. cbv zeta in X. destruct (andb_prop _ _ X) as [X1 T]. destruct (andb_prop _ _ X1) as [X2 W]. destruct (andb_prop _ _ X2) as [X3 K]. destruct (andb_prop _ _ X3) as [I J].
 pose proof (proj1 (forallb_forall _ _) T (Z.to_nat q) ltac:(apply in_seq;lia)) as V.
 unfold check in V. rewrite Z2Nat.id in V by lia. cbv zeta in V. destruct (andb_prop _ _ V) as [V0 S]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 R]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 P]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 M]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 G]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 F]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 E]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 D]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 C]. clear V. rename V0 into V.
 apply Z.eqb_eq in V. rename V into A.
 pose proof (status d st H (cur (route q)) (NpcDeepLdKeep.state st q) (width_ok _ _ _ C) ltac:(rewrite A;reflexivity)) as U.

 exact (read _ _ _ _ _ H Q direct_ok eq_refl P (unequal _ _ H _ _ _ 9 _ E Y9 ltac:(lia) U)).
Qed.
Import ExLoadQueue.
Lemma masked d st q r:observed d st -> 0<=q<64 -> NpcDeepLdKeep.state st q<>9 ->
 In r ExLoadQueue.lanes -> flag st (id (live_in r))=true -> word st (id (first r))<>q.
Proof.
 intros H Q X I A Y.
 change (In r (map data ports)) in I. apply in_map_iff in I as (c&<-&I).
 destruct (NpcDeepLdDirect.checked c I) as (l&a&V&D&U).
 destruct (proj1 (Forall_forall _ _) all _ I) as (_&_&W&_).
 pose proof (logical d st H _ _ _ _ _ U (RobFlags.bit_at _ _ H _ V)
   (tap_bit _ _ H _ _ _ (width_of _ _ _ D))) as T.
 rewrite (ReadRoute.bit_value _ _ _ _ T),andb_true_iff,(NpcDeepLdDirect.check _ _ H _ _ W D),Y,
  (excluded _ _ _ H Q X) in A. discriminate (proj2 A).
Qed.
Lemma response d st q z:observed d st -> 0<=q<64 -> NpcDeepLdKeep.state st q<>9 ->
 NpcDeepLdIqLsuClean.lane st q z -> z=ExLoadBank.read st q.
Proof.
 intros H Q X (c&[p r]&I&_&Y&->).
 pose proof (in_combine_r _ _ _ _ (in_combine_r _ _ _ _ I)) as G.
 cbn [snd] in Y|-*. unfold ExLoadQueue.response,take.
 destruct (flag st (id (live_in r))) eqn:F.
 - exfalso. unfold address in Y. rewrite F in Y. exact (masked _ _ q r H Q X G F (eq_sym Y)).
 - now rewrite <-Y.
Qed.
Definition base n:=ReadZero.id (NpcDeepLdIqLsuDataPins.port (Z.of_nat n) 13%nat)=?282481.
Lemma bases:forallb base (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma direct d st q:observed d st -> 0<=q<64 -> NpcDeepLdKeep.state st q<>9 ->
 NpcDeepLdIqLsuCapture.direct st q=false.
Proof.
 intros H Q X.
 pose proof (proj1 (forallb_forall _ _) bases (Z.to_nat q) ltac:(apply in_seq;lia)) as E.
 unfold base in E. rewrite Z2Nat.id in E by lia. apply Z.eqb_eq in E.
 unfold NpcDeepLdIqLsuCapture.direct,NpcDeepLdIqLsuBank.val.
 rewrite E,(NpcDeepLdIqLsuDirect.actual _ _ H q Q).
 destruct (existsb _ _) eqn:Y;[|reflexivity].
 apply existsb_exists in Y as (c&I&J). unfold NpcDeepLdIqLsuDirect.hit in J. rewrite andb_true_iff,Z.eqb_eq in J.
 destruct J as [A B]. exfalso.
 apply (masked _ _ q (data c) H Q X);[change (In (data c) (map data NpcDeepLdIqLsuDirect.portset));now apply in_map| |exact B].
 assert (M:fire c=live_in (data c)).
 { destruct I as [<-|[<-|[<-|[<-|[]]]]];reflexivity. }
 now rewrite <- M.
Qed.
End NpcDeepLdIqLsuWbp.
