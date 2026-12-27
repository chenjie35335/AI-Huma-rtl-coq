From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataRows HumaDutStqDataStage HumaDutStqDataReg
  HumaDutStqStaRows HumaDutStqStaMux HumaDutStqStaStage HumaDutRetire HumaDutTvec
  HumaDutStqStaExec0 HumaDutStqStaExec1 HumaDutStqStaExec2.
Import StqDataRows StqDataStage StqStaRows StqStaStage.
From Huma Require Import HumaDutStqStaReg HumaDutStqDataHit.
Import StqStaReg.
From Huma Require Import HumaDutStqStaWitness.
From Huma Require Import HumaDutPipelineExec.
Module StqFastTypeScReg.
Definition atom := FieldInfo 14 110 1.
Definition issued st p := cut (word st (id (uop p))) 127 1.
Lemma alu_issue st p :
 cut (contents st (issue p)) 110 1 = issued st p.
Proof.
 unfold issue;fields.
 exact (StqDataReg.nested (word st (id (uop p))) 125 3 2 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Lemma held st p :
 cut (contents st (hold p)) 110 1 = prior st p atom mod 2.
Proof. unfold hold;fields;apply cut_zero;lia. Qed.
Lemma routed st p :
 cut (contents st (packet p)) 110 1 = cut (word st (id (picked p))) 110 1.
Proof.
 unfold packet;fields.
 exact (StqDataReg.nested (word st (id (picked p))) 58 199 52 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Lemma verified p : member_port p -> saved p 14 110 1.
Proof. intros [<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Definition next_value st p (b:bool) :=
 if b then if flag_of st (advance p) then issued st p else prior st p atom mod 2 else 0.
Lemma d_input d st p b :
  observed d st -> cert p -> member_port p -> rd d st 2 = value 1 (Z.b2z b) ->
  cut (word st (id (next p))) 110 1 = next_value st p b.
Proof.
  intros H (A & N & B & C & F & R & S & _) K I.
  destruct (PipelineExec.select_packet _ _ (advance p) (picked p) (next p)
    (issue p) (hold p) (packet p) 257 b H A B C F eq_refl eq_refl eq_refl ltac:(lia) R S I)
    as [V D]. rewrite D.
  destruct b;[|reflexivity].
  rewrite routed,V. unfold next_value.
  destruct (flag_of st (advance p));[apply alu_issue|apply held].
Qed.
Lemma latched d st after p :
  observed d st -> DutEdge.updates d st after -> cert p -> member_port p ->
  prior after p atom = cut (word st (id (next p))) 110 1.
Proof.
  intros H U C F. pose proof (verified _ F) as R.
  destruct C as (_ & N & _).
  exact (PipelineExec.latch _ _ _ (next p) (flop p 14) 257 110 1 H U
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) N R).
Qed.
Theorem step start env snapshots j p :
  DutTrace.legal start env snapshots (S j) -> cert p -> member_port p ->
  prior (fst (snapshots (S j))) p atom =
  next_value (fst (snapshots j)) p (LoadLogic.flag (env j) 2).
Proof.
  intros L C K.
  exact (PipelineExec.step start env snapshots j (fun st=>prior st p atom)
    (fun st=>cut (word st (id (next p))) 110 1) (fun st=>next_value st p) L
    (fun d st a H U=>latched d st a p H U C K)
    (fun d st b H=>d_input d st p b H C K)).
Qed.
Fixpoint carries (env:nat -> State) (s:nat->IFF) j p :=
 match j with
 | O => False
 | S k => LoadLogic.flag (env k) 2 = true /\
    if flag_of (fst (s k)) (advance p) then issued (fst (s k)) p = 0 else carries env s k p
 end.
Lemma carried start env s k p : DutTrace.legal start env s k -> member_port p ->
 carries env s k p -> prior (fst (s k)) p atom=0.
Proof.
 induction k as [|k IH];intros L P;[contradiction|].
 rewrite (step _ _ _ _ _ L (checked _ P) P). cbn [carries].
 intros [A B]. unfold next_value. rewrite A.
 destruct (flag_of _ _);[exact B|]. rewrite (IH (DutEdge.previous _ _ _ _ L) P B). reflexivity.
Qed.
End StqFastTypeScReg.

