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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutWalkNext HumaDutWalkNextBits HumaDutWalkNextPa
  HumaDutWalkTrace HumaDutWalkPorts HumaDutRetirement.
Import WalkNext LoadLogic.
From Huma Require Import HumaDutWalkNextStep HumaDutWalkNextGate HumaDutWalkNextRef
  HumaDutInterrupt HumaDutCsrEvent.
Import WalkGate WalkRef.
From Huma Require Import HumaDutWalkNextMode HumaDutPipelineWalk HumaDutPipelineFenceDecode
 HumaDutCsrPathRequest HumaDutCsrPathField HumaDutGprOriginMatch HumaDutGprOrigin HumaDutStqFastTypeQNoA
 HumaDutLdEnable HumaDutPtwNextQuery HumaDutLoadHistory.
Module PipelineZicsrWalk.
Definition fetch old st i:=
  (enabled_i st = true -> iv old i true = true /\
    bitSlice (WalkNext.fetch old i) 96 128 = address st true true) /\
  (ask_i0 st = true -> iv old i false = true /\
    bitSlice (WalkNext.fetch old i) 64 96 = address st true false) /\
  negb (FetchValid.fault old i) = ok st /\
  (ok st = true -> WalkPa.physical old i = fetch_pa st).

Lemma asserted b : Z.b2z b=1 <-> b=true.
Proof. destruct b;intuition discriminate. Qed.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Lemma pins : CsrIrq.arbitration old st -> CsrIrq.taken old=false ->
 (flag st 100163=ask_d st /\ flag st 100179=ask_d0 st /\
  flag st 100193=enabled_i st /\ flag st 100216=ask_i0 st /\ word st 100065=Z.b2z (ok st)) /\
 ((ask_d st=true -> word st 100166=address st false true) /\
  (ask_d0 st=true -> word st 100188=address st false false) /\
  (enabled_i st=true -> word st 100207=address st true true) /\
  (ask_i0 st=true -> word st 100226=address st true false) /\ word st 100039=fetch_pa st).
Proof.
 intros [C _] T. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A. fold st in A.
 assert (N : PhysicalGuard.read d st 208728 false).
 { pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as K.
   now rewrite (Interrupt.selected _ _ H A), <- C, T in K. }
 assert (V : PhysicalGuard.read d st 104581 true) by
   exact (Frame.read_at _ _ H 104581 1 105 113 _ ltac:(vm_compute;auto) (proj1 A)).
 exact (conj (queries _ _ H V N) (addresses _ _ H V N)).
Qed.
Lemma bridge : CsrIrq.arbitration old st -> CsrIrq.taken old=false ->
 (WalkTrace.contract st i <-> WalkMode.records old st i).
Proof.
 intros Arb T. pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 pose proof (FetchValid.previous _ _ _ _ i L I E) as F. fold old st in F.
 unfold WalkTrace.contract. rewrite F,T. split;[|exact (WalkMode.refine _ _ _ _ L E Arb T)].
 destruct (packets _ _ _ _ i L I) as (D1 & D2 & A1 & A2 & A3 & A4).
 pose proof (WalkBits.previous_valid _ _ _ _ i true L I E) as U.
 pose proof (WalkBits.previous_valid _ _ _ _ i false L I E) as Y.
 pose proof (WalkPa.previous_pa _ _ _ _ i L I) as Q.
 fold old st in D1,D2,A1,A2,A3,A4,U,Y,Q. unfold iv_col in U,Y.
 destruct (pins Arb T) as [(G&H&J&K&R) (B&B0&W&W0&P)].
 rewrite D1,D2,A1,A2,A3,A4,U,Y,T,Q,G,H,J,K,R,P. cbn [andb negb].
 intros (D&D0&X&X0&V&M). unfold WalkMode.records.
 refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
 - intro Z. rewrite <-(B Z). exact (D Z).
 - intro Z. rewrite <-(B0 Z). exact (D0 Z).
 - intro Z. rewrite <-(W Z),<-asserted. exact (X Z).
 - intro Z. rewrite <-(W0 Z),<-asserted. exact (X0 Z).
 - destruct (negb (FetchValid.fault old i)),(ok st);try reflexivity;discriminate V.
 - intro Z. apply M. unfold flag. rewrite R,Z. reflexivity.
Qed.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis Arb:CsrIrq.arbitration old st.
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis K:CsrPathRequest.candidate x=true.
Lemma no_data : ask_d st=false /\ ask_d0 st=false.
Proof.
 assert (Z:x mod 128=115).
 { rewrite <-PipelineFenceDecode.low. pose proof (proj1 (CsrPathRequest.code _) K) as C.
   unfold CsrPathField.kind in C. destruct C as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity. }
 destruct (ask_d st) eqn:Q.
 - destruct (proj1 (PipelineWalk.data_request _ _ _ _ L E N Q)) as [X|X];fold i x in X;lia.
 - unfold ask_d0,ask_d in *. rewrite andb_assoc,Q. auto.
Qed.
Lemma only : WalkMode.records old st i <-> fetch old st i.
Proof.
 destruct no_data as [X Y]. unfold WalkMode.records,fetch. rewrite X,Y. split.
 - intros (_&_&F). exact F.
 - intro F. split;[discriminate|split;[discriminate|exact F]].
Qed.
Lemma inactive : flag st 100163=false /\ flag st 100179=false.
Proof.
 assert (B:CsrIrq.taken old=false) by (apply orb_false_iff in T;tauto).
 destruct (pins Arb B) as [(D&D0&_) _]. rewrite D,D0. exact no_data.
Qed.
Theorem contract : WalkTrace.contract st i <-> fetch old st i.
Proof.
 assert (B:CsrIrq.taken old=false) by (apply orb_false_iff in T;tauto).
 rewrite (bridge Arb B). exact only.
Qed.
End Trace.
End PipelineZicsrWalk.
