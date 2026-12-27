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
From Huma Require Import HumaDutFrame HumaDutSelect.
Import Frame Select.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

Import LoadLogic.
From Huma Require Import HumaDutCsrIrq HumaDutReadRoute.

From Huma Require Import HumaDutReclaim.
From Huma Require Import HumaDutRobFlags.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutReadZero HumaDutPc.

From Huma Require Import HumaDutExLoadMux.

From Huma Require Import HumaDutExLoadQueue HumaDutNpcDeepLdKeep HumaDutExLoadBits.
From Huma Require Import HumaDutNpcDeepLdMask.
From Huma Require Import HumaDutNpcDeepLdEligible.
From Huma Require Import HumaDutNpcDeepLdPickMask HumaDutNpcDeepLdPickPrefix.
From Huma Require Import HumaDutNpcDeepLdPickRequest.
From Huma Require Import HumaDutNpcDeepLdPickRoute.
From Huma Require Import HumaDutNpcDeepLdBound HumaDutNpcDeepLdEval HumaDutNpcBankCheck.
From Huma Require Import HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdResponse.

From Huma Require Import HumaDutPipelineLoadWordMux HumaDutNpcDeepLdIqLsuWbp HumaDutPipelineLoadChannel HumaDutExLoadFinal HumaDutExLoadPaths.
Module PipelineLoadDeviceSeen.
Import ReadZero NpcDeepLdEval NpcBankCheck NpcDeepLdMask NpcDeepLdResponse NpcDeepLdEligible ExLoadQueue.
Definition queued st q:=let v:=NpcDeepLdKeep.state st q in (v=?6)||PipelineLoadWordMux.device st q.
Lemma excluded d st q:observed d st -> 0<=q<64 -> PipelineLoadDeviceSeen.queued st q=false ->
 Z.testbit (word st 94451) q=false.
Proof.
 intros H Q Y.
 unfold PipelineLoadDeviceSeen.queued in Y. cbv zeta in Y. rewrite !orb_false_iff,!Z.eqb_neq in Y.
 destruct Y as [Y6 Y8].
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
 pose proof (NpcDeepLdEligible.read _ _ _ _ _ H Q (bus_ok _ _ J) eq_refl R (unequal _ _ H _ _ _ 6 _ F Y6 ltac:(lia) U)) as Z0.
   pose proof (NpcDeepLdEligible.read _ _ _ _ _ H Q (bus_ok _ _ K) eq_refl S
     (flag_off d st H _ (width_of _ _ _ (drive_ok _ _ _ _ M)) Y8)) as Z1.
   pose proof (ArbBus.evaluate _ _ _ H (bus_ok _ _ J)) as Y0.
   pose proof (ArbBus.evaluate _ _ _ H (bus_ok _ _ K)) as Y1.
   pose proof (ExLoadBits.drive d st H out 64 _ _ ltac:(lia) (drive_ok _ _ _ _ W)
    (ExLoadBits.disjunction d st 64 _ _ _ _
      (ExLoadBits.from_good d st 64 _ _ Y0) (ExLoadBits.from_good d st 64 _ _ Y1)) q Q) as L0.
   unfold ExLoadBits.test in L0. rewrite Z0,Z1 in L0. exact L0.
Qed.

Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Import NpcDeepLdPickMask NpcDeepLdPickPrefix NpcDeepLdPickRequest.
Lemma encoded j: (j<4)%nat -> flag st (id (accept j))=true ->
 PipelineLoadDeviceSeen.queued st (word st (id (encoder j)))=true.
Proof.
 intros J V. destruct (signals _ J) as (A&B&_&D).
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D
   (RobFlags.bit_at _ _ H _ A) (RobFlags.bit_at _ _ H _ B))), andb_true_iff in V.
 destruct V as [X _].
 change ((bitSlice (word st (id (pre j))) 63 (63+1)=?1)=true) in X.
 rewrite Reclaim.extract in X by lia.
 destruct (scheduled _ _ H _ J X) as [Q T].
 destruct (PipelineLoadDeviceSeen.queued _ _) eqn:S;[reflexivity|].
 pose proof (excluded d st _ H Q S) as F.
 rewrite (passes _ _ H _ Q F _ J) in T. discriminate.
Qed.

Import NpcDeepLdPickRoute.
Definition ready xs := good d st 1 (enable xs) (bit_on st xs) /\ good d st 6 (index xs) (pos st xs) /\
 (bit_on st xs=1 -> PipelineLoadDeviceSeen.queued st (pos st xs)=true).
Theorem chooses xs : wired xs -> ready xs.
Proof.
 induction xs as [|x ys IH].
 - intros _. unfold ready. cbn [enable index pos bit_on]. split;[split;[lia|reflexivity]|].
   split;[split;[lia|reflexivity]|discriminate].
 - intros (J&P&T&U&V&A). destruct (IH A) as (B&C&D).
   destruct (signals _ J) as (_&_&E&K).
   pose proof (logical _ _ H _ _ _ _ _ T (tap_bit _ _ H _ _ _ (width_of _ _ _ K))
     (RobFlags.bit_at _ _ H _ P)) as R.
   pose proof (mux _ _ H _ _ _ _ _ _ _ _ 1 _ U ltac:(lia) R ltac:(split;[lia|reflexivity]) B) as S0.
   pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ V ltac:(lia) R (PhysicalPc.get _ _ H _ _ _ _ E) C) as S1.
   unfold ready. cbn [enable index pos bit_on].
   rewrite (ExLoadMux.write _ _ H (avail x) _ _ (width_of _ _ _ U) (proj2 S0)),
    (ExLoadMux.write _ _ H (target x) _ _ (width_of _ _ _ V) (proj2 S1)).
   split;[exact S0|]. split;[exact S1|]. destruct (flag st (id (accept (n x))) && _) eqn:X.
   + intros _. exact (encoded _ J (proj1 (andb_prop _ _ X))).
   + exact D.
Qed.

Import NpcDeepLdBound.
Lemma route c:In c NpcDeepLdMask.ports -> flag st (id (fire c))=true ->
 flag st (id (live_in (data c)))=false -> PipelineLoadDeviceSeen.queued st (address st (data c))=true.
Proof.
 intros I A F. unfold address. rewrite F.
 destruct (outputs _ I) as (x&xs&U&X&W).
   pose proof (proj1 (Forall_forall _ _) NpcDeepLdPickRoute.cert _ W) as Y.
   destruct (chooses _ Y) as (_&_&K).
   pose proof (proj1 (Forall_forall _ _) NpcDeepLdMask.all _ I) as (_&V&_).
   destruct Y as (_&_&_&Z0&_).
   rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H _ _ _ _ _ _ _ U
    (tap_bit _ _ H _ _ _ V) (tap_bit _ _ H _ _ _ (width_of _ _ _ Z0)))),F in A.
   rewrite X. apply K. apply Z.eqb_eq. exact A.
Qed.

End Circuit.
Lemma source d st q c e:observed d st -> 0<=q<64 ->
 In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) ->
 flag st (id(ExLoadMux.ld c))=true -> ExLoadQueue.address st (snd e)=q ->
 NpcDeepLdKeep.state st q=8 -> PipelineLoadWordMux.device st q=true.
Proof.
 intros H Q M F Y A.
 assert (B:exists v,In v NpcDeepLdMask.ports /\ fire v=ExLoadMux.ld c /\ data v=snd e).
 { refine (proj1 (Forall_forall (fun h=>exists v,In v NpcDeepLdMask.ports /\ fire v=ExLoadMux.ld (fst h) /\ data v=snd (snd h)) _) _ (c,e) M).
   constructor;[exists c0;split;[now left|split;reflexivity]|].
   constructor;[exists c1;split;[right;now left|split;reflexivity]|].
   constructor;[exists c2;split;[right;right;now left|split;reflexivity]|].
   constructor;[exists c3;split;[right;right;right;now left|split;reflexivity]|].
   constructor. }
 destruct B as (v&I&J&K).
 destruct (flag st (id (live_in (snd e)))) eqn:T.
 - exfalso. eapply (NpcDeepLdIqLsuWbp.masked d st q (snd e) H Q ltac:(lia));[destruct e;exact (in_combine_r _ _ _ _ (in_combine_r _ _ _ _ M))|exact T|].
   unfold address in Y. now rewrite T in Y.
 - pose proof (route d st H _ I ltac:(now rewrite J) ltac:(now rewrite K)) as D.
   rewrite K,Y in D. unfold queued in D. now rewrite A in D.
Qed.
End PipelineLoadDeviceSeen.
