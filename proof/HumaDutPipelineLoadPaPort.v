From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutArbBus HumaDutExLoadResponse.
From Huma Require Import HumaDutExLoadAgSelect HumaDutStq.
From Huma Require Import HumaDutNpcDeepLdIqLsuValid.
From Huma Require Import HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.

From Huma Require Import HumaDutPipelineWritePriority HumaDutPipelineWriteEvidence HumaDutPipelineWriteMixed HumaDutPipelineWriteLaunch.

From Huma Require Import HumaDutPipelineWriteWinner HumaDutPipelineWriteSelect HumaDutPipelineWriteEpoch HumaDutPipelineOverlap HumaDutResultCheck HumaDutNpcBankCheck
 HumaDutPipelineLoadPaEarly HumaDutPipelineLoadPaReason HumaDutPipelineLoadPaTransit HumaDutNpcDeepLdEval HumaDutNpcDeepRelay.
Module PipelineLoadPaPort.
Import NpcDeepLdIqLsuStage NpcDeepLdIqLsuValid NpcDeepLdIqLsuPairs PipelineWritePriority PipelineWriteWinner PipelineWriteEpoch NpcBankCheck.
Local Opaque tap PipelineOverlap.lane hit.
Definition report st q i:=StqWrite.cut (word st (id (tap q i 0))) 3 12.
Definition payload_value st i:=word st (id (packet (line i))).
Lemma link q:0<=q<64 -> id (PipelineOverlap.lane q 20%nat)=id (hit q 17).
Proof.
 intro Q. assert (C:forallb (fun n=>let r:=Z.of_nat n in id (PipelineOverlap.lane r 20%nat)=?id (hit r 17)) (seq 0 64)=true) by (vm_compute;reflexivity).
 pose proof (proj1 (forallb_forall _ _) C (Z.to_nat q) ltac:(apply in_seq;lia)) as A.
 cbv beta zeta in A. rewrite Z2Nat.id,Z.eqb_eq in A by lia. exact A.
Qed.
Section Run.
Variables (d st:State) (q:Z).
Hypotheses (H:observed d st) (Q:0<=q<64).
Lemma valid:PipelineLoadPaEarly.select st q=true -> word st (id (hit q 17))=1.
Proof.
 pose proof PipelineOverlap.checked as C. cbv zeta in C. rewrite forallb_forall in C.
 specialize (C (Z.to_nat q) ltac:(apply in_seq;lia)). rewrite Z2Nat.id in C by lia.
 unfold PipelineOverlap.verify in C. set (p:=PipelineOverlap.lane q) in *.
 destruct (andb_prop _ _ C) as [C1 A]. destruct (andb_prop _ _ C1) as [C2 B].
 destruct (andb_prop _ _ C2) as [C3 D]. destruct (andb_prop _ _ C3) as [C4 E]. destruct (andb_prop _ _ C4) as [_ F].
 unfold NpcDeepLdEval.test in A. apply drive_ok in A,B,D.
 pose proof (logical _ _ H _ _ _ _ _ B (tap_bit _ _ H _ _ _ (width_ok _ _ _ E))
    (tap_bit _ _ H _ _ _ (width_of _ _ _ A))) as M.
 pose proof (logical _ _ H _ _ _ _ _ D M (tap_bit _ _ H _ _ _ (width_ok _ _ _ F))) as V.
 unfold PipelineLoadPaEarly.select. fold p. rewrite (ReadRoute.bit_value _ _ _ _ V).
 intro G. pose proof (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ G)))) as X.
 rewrite <- (link _ Q). fold p. pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ E)) as R.
 rewrite X in R. unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ R)). reflexivity.
Qed.
Lemma mux i:(14<=i<18)%nat ->
 report st q i=if target st q i then payload_value st i else
 (if Nat.eqb i 14 then 0 else report st q (i-1)).
Proof.
 intro I. destruct (wires _ _ Q I) as (_&_&_&D).
 destruct (payload i I) as (Y&W&_).
 pose proof (ArbBus.evaluate _ _ _ H Y) as X. rewrite W in X.
 assert (U:Select.good d st 15 (prior q i) (if Nat.eqb i 14 then 0 else word st (id (tap q (i-1) 0)))).
 { unfold prior. destruct (Nat.eqb_spec i 14);[split;[lia|reflexivity]|].
   destruct (wires q (i-1)%nat Q ltac:(lia)) as (_&_&_&D1).
   exact (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D1)). }
 unfold report. rewrite (ExLoadResponse.conditional _ _ H _ 15 _ _ _ _ _ _ ltac:(lia) D (gate d st q H Q i I) X U).
 destruct (target _ _ _).
 - cbv [bus_in ArbBus.val ArbBus.width]. rewrite StqWrite.cut_split by lia. rewrite StqWrite.cut_zero by lia. apply Z.mod_small. exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 (NpcDeepLdIqLsuValid.checked _ I)))))))))))).
 - destruct (Nat.eqb i 14);reflexivity.
Qed.

Lemma find i:(14<=i<18)%nat -> word st (id (hit q i))=1 ->
 exists l,(14<=l<=i)%nat /\ target st q l=true /\ report st q i=payload_value st l.
Proof.
 induction i as [|i IH];[lia|]. intros I K.
 pose proof (proj2 (proj2 (proj2 (proj2 (PipelineWriteEpoch.verified _ Q))))) as W.
 rewrite (PipelineWriteSelect.sample _ _ _ H Q _ hit 1 (RV.lit 1 1) 1 I ltac:(lia) ltac:(split;[lia|reflexivity])
    (fun j J=>width_of _ _ _ (proj1 (proj2 (W j J)))) (proj1 (proj2 (W _ I)))) in K.
 rewrite (mux _ I). destruct (target st q (S i)) eqn:G.
 - exists (S i). split;[lia|auto].
 - destruct (Nat.eqb_spec (S i) 14);[discriminate|].
   replace (S i-1)%nat with i in K |- * by lia. destruct (IH ltac:(lia) K) as (l&L&E&T). exists l. split;[lia|auto].
Qed.
Theorem pick:PipelineLoadPaTransit.decis st q=true ->
 exists i,(14<=i<18)%nat /\ NpcDeepLdIqLsuPairs.valid st i=true /\ address st i=q /\ payload_value st i<>1024.
Proof.
 intros D. destruct (andb_prop _ _ D) as [P V].
 destruct (find 17%nat ltac:(lia) (valid P)) as (i&I&T&E). apply andb_prop in T as [Y Z].
 exists i. split;[lia|]. split;[exact Y|]. split;[now apply Z.eqb_eq|].
 intros X. rewrite X in E. unfold report in E. rewrite (proj1 (wires _ 17%nat Q ltac:(lia))) in E.
 unfold PipelineLoadPaReason.cause,PipelineOverlap.code in V.
 change (negb ((StqWrite.cut (word st (id (PipelineOverlap.lane q 17%nat))) 12 3=?2) &&
  (StqWrite.cut (word st (id (PipelineOverlap.lane q 17%nat))) 9 3=?0))=true) in V.
 rewrite <- (NpcDeepRelay.sub (word st (id (PipelineOverlap.lane q 17%nat))) 3 12 12 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),
  <- (NpcDeepRelay.sub (word st (id (PipelineOverlap.lane q 17%nat))) 3 12 9 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),E in V. discriminate.
Qed.
End Run.
End PipelineLoadPaPort.
