From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutCapture.
Import Bus Capture.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.

Import LoadLogic.
From Huma Require Import HumaDutLoadHistory.
From Huma Require Import HumaDutFetchLine.

From Huma Require Import HumaDutGprOrigin HumaDutCsrIrq HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutSqNextReplay HumaDutLdStep HumaDutLdEnable
 HumaDutLdRefine HumaDutLoadTrace HumaDutCapture3.

From Huma Require Import HumaDutPipelineFetchReport HumaDutPipelineWidth HumaDutFrontRetired
 HumaDutFrontTranslation HumaDutGprOrigin HumaDutGprOriginMatch HumaDutGprOriginCommit
 HumaDutSharedIssue HumaDutStqFastTypeQNoA HumaDutStqFastTypeStore HumaDutStqFastTypeNormal
 HumaDutIrqWinner HumaDutOrdinaryEntry HumaDutIrqExact HumaDutFaultData.
From Huma Require Import HumaDutEdgeRetire HumaDutLoadFetch.
From Huma Require Import HumaDutLoadDecode HumaDutFrame HumaDutLdStep.
From Huma Require Import HumaDutPipelineEnable.
From Huma Require Import HumaDutPipelineSv32Load HumaDutSeqFetch HumaDutLdTrace.
From Huma Require Import HumaDutGprOrigin HumaDutGprCommit HumaDutNoWrite HumaDutGprAddr
 HumaDutRetire.

From Huma Require Import HumaDutSequential HumaDutLdEnable HumaDutNoWrite.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginMatch HumaDutResultRd.
From Huma Require Import HumaDutPipelineWidth HumaDutStqFastTypeQNoA HumaDutRdStep.
From Huma Require Import HumaDutGprPositive HumaDutGprPositiveOp HumaDutGprPositivePins
 HumaDutResultRd HumaDutRdLookup HumaDutStqFastTypeRetire.
From Huma Require Import HumaDutPipelineLoadPorts HumaDutPipelineLoadReport HumaDutGprAddr
 HumaDutStqFastTypeStore HumaDutPipelineFlow HumaDutGprCommit HumaDutRdPlan
 HumaDutPipelineStoreMasks HumaDutIrqWinner.
From Huma Require Import HumaDutLoadDecode HumaDutRdDecode HumaDutLoadCore HumaDutOrdinaryEntry HumaDutReadRoute.
From Huma Require Import HumaDutGprOrigin HumaDutGprCommit HumaDutNoWrite HumaDutGprData.

From Huma Require Import HumaDutSequential HumaDutNoWrite.
From Huma Require Import HumaDutGprOriginMatch HumaDutUValue HumaDutExLoadReplay.
From Huma Require Import HumaDutPipelineWidth HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutRdLookup HumaDutExLoadReplay HumaDutUValue.
From Huma Require Import HumaDutPipelineLoadPorts HumaDutPipelineLoadReport HumaDutStqFastTypeStore
 HumaDutGprData HumaDutGprCommit HumaDutRdPlan HumaDutPipelineStoreMasks HumaDutIrqWinner.
From Huma Require Import HumaDutLoadDecode HumaDutRdDecode HumaDutLoadCore HumaDutReadRoute.
From Huma Require Import HumaDutPipelineLoadAddress HumaDutPipelineLoadPayload
 HumaDutUpper HumaDutResultPath.
From Huma Require Import HumaDutPipelineLoadExact HumaDutPipelineLoadAddress
 HumaDutPipelineLoadWrite HumaDutPipelineGprReverse HumaDutRobFlags HumaDutStoreTrace
 HumaDutStoreDecode HumaDutCapture0 HumaDutSlotsBank0 HumaDutFenceNextFetch HumaDutFence
 HumaDutPipelineFenceDecode HumaDutFenceNextDenied HumaDutLoadAddress.
Module PipelineLoadFlushPorts.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis Arb:CsrIrq.arbitration old st.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.
Hypothesis Kind:RobFlags.kind old i=5.
Theorem disabled : PhysicalEvent.passes st 18.
Proof.
 apply (PipelineEnable.checker18 _ _ _ _ L N). intro. split;[exact Arb|].
 intro. left. unfold PipelineEnable.other. fold i x.
 rewrite (StqFastTypeStore.load_opcode _ K). split;discriminate.
Qed.
Lemma enabled : LoadDecode.enabled st=true /\ LoadHistory.fire st i=true.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act.
 pose proof (LdStep.fire d st H old i Act Arb (LdRefine.reference _ _ _ _ L Act)) as Y.
 rewrite T in Y.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as J.
 assert (U:LdStep.instruction st i=LoadHistory.key x).
 { unfold LdStep.instruction,st,i. rewrite (FetchLine.previous _ _ _ _ _ L J),
     (Sequential.instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) J).
   rewrite <- (proj2 (PipelineWidth.instruction _ _ _ _ L N E)). reflexivity. }
 rewrite U,K in Y. split;[|exact Y].
 unfold LoadHistory.fire in Y.
 pose proof (LoadFetch.fetch _ _ _ _ L Act) as R. fold st i in R.
 unfold LoadDecode.enabled,LoadDecode.load,hit. rewrite LoadHistory.canonical,R.
 destruct (LoadDecode.accepted st);[exact Y|discriminate].
Qed.
Theorem checker17 : PhysicalEvent.passes st 17.
Proof.
 refine (LoadTrace.activate _ _ _ _ 17%nat L ltac:(lia) _). intros d H Act.
 destruct (Slots.on_trace _ _ _ _ L) as [J Route].
 refine (LoadTrace.valid d st H i Act J Route _).
 rewrite (proj1 enabled), <- (proj1 (LoadTrace.columns st i J)).
 unfold st. rewrite (Capture.previous _ _ _ _ _ _ _ L ld_en_ff).
 pose proof (LdTrace.retired _ _ _ _ L E) as U. fold old i in U.
 fold old. rewrite U.
 assert (Ty:LdEnable.kind old i=5) by exact Kind.
 rewrite Ty. rewrite T. reflexivity.
Qed.
Lemma suppressed n:(21<=n<=23)%nat -> PhysicalEvent.passes st n.
Proof.
 intro B. refine (LoadTrace.activate _ _ _ _ n L ltac:(lia) _). intros d H Act.
 pose proof (proj1 (enabled)) as W.
 pose proof (proj1 (StoreDecode.trace _ _ _ _ L Act)) as Y. fold st in Y.
 unfold StoreDecode.enabled,LoadDecode.writing in Y.
 fold st in W.
 rewrite (LoadDecode.no_store _ W),andb_false_r in Y.
 destruct (StoreTrace.no_payload d st H Y) as (R&S&T0).
 assert (n=21 \/ n=22 \/ n=23)%nat as [->|[->| ->]] by lia;assumption.
Qed.
Lemma pair : 
 (PhysicalEvent.passes st 19 /\ PhysicalEvent.passes st 20 <-> PipelineLoadExact.fields env s j).
Proof.
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act.
 pose proof (proj1 (enabled)) as Y.
 unfold PipelineLoadExact.fields. unfold st. rewrite (PipelineLoadExact.address _ _ _ _ L E Y),(PipelineLoadExact.width _ _ _ _ L E Y).
 fold old st i x.  assert (U:LoadDecode.size st=LoadHistory.bits (LoadHistory.key x)).
 { pose proof (LoadFetch.fetch _ _ _ _ L Act) as R. fold st i in R.
   fold st in Y. unfold LoadDecode.enabled in Y. apply andb_prop in Y as [Y _]. apply andb_prop in Y as [Y _]. rewrite Y in R.
   unfold LoadDecode.size,hit. rewrite LoadHistory.canonical,R.
   pose proof (PipelineStoreMasks.raw _ _ _ _ L E N) as W. fold st i x in W. now rewrite W. }
 now rewrite U.
Qed.

Lemma fence:FenceTrace.contract st i.
Proof.
 apply (FenceFetch.contract _ _ _ _ L E). intros _ _.
 change (FenceFetch.decoded (fst(s j)) i (FetchLine.instruction (fst(s j)) i)).
 rewrite (Sequential.instruction _ _ _ _ i (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))).
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as X. fold i x in X. rewrite <-X.
 pose proof (StqFastTypeStore.load_opcode _ K) as O. rewrite <-PipelineFenceDecode.low in O.
 split;[intros Y;rewrite Y in O;discriminate|].
 split;[intros Y;rewrite Y in O;discriminate|].
 intro B. rewrite (FenceDenied.lower _ B) in O. discriminate.
Qed.
Lemma raw: x=word st 209152 /\ flag st 7237=false.
Proof.
 pose proof (proj1 enabled) as Z.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act.
 unfold LoadDecode.enabled in Z. apply andb_true_iff in Z as [Acc Z].
 apply andb_true_iff in Acc as [Acc _]. apply negb_true_iff in Z. split.
 - pose proof (LoadFetch.fetch _ _ _ _ L Act) as W. fold st i in W. rewrite Acc in W.
   unfold st,i in W. rewrite (PipelineStoreMasks.raw _ _ _ _ L E N) in W. exact (eq_sym W).
 - destruct (LoadDecode.decode_logic d st H Act) as (_&_&Q&_).
   rewrite (ReadRoute.bit_value _ _ _ _ Q). unfold LoadDecode.failed. rewrite Z,andb_false_r. reflexivity.
Qed.
Lemma address : GprCommit.destination old i=bitSlice x 7 12 /\
 GprAddr.rd st (FetchLine.instruction old i)=bitSlice x 7 12.
Proof.
 pose proof Arb as C. pose proof T as Trap.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as J. fold i in J.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeRetire.clean _ _ _ _ i L J E T) as B.
 unfold LdEnable.trap in Trap. apply orb_false_iff in Trap as [U V]. split.
 - pose proof (StqFastTypeStore.load_opcode _ K) as Op.
   unfold x,old,i in *. destruct j as [|j0].
   { destruct E as [_ [R _]]. destruct P as (m & ins & outs & rows & _ & _ & _ & _ & _ & F0 & _).
     discriminate (Retire.unique _ _ _ _ _ R F0). }
   unfold old,x in *. rewrite (GprPositive.destination _ _ _ _ _ P J),B,U;[reflexivity|].
   unfold GprPositiveOp.writer,GprPositivePins.codes. cbn [In]. right;right;right;right;left;symmetry;exact Op.
 - destruct (Frame.at_edge _ _ _ _ L) as [d H].
   pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act.
   pose proof (RdStep.accepted d st old H Act C U V) as Acc.
   assert (R:ResultRd.trapped st=false).
   { unfold ResultRd.trapped. rewrite (LdStep.irq d st H Act),<-(proj1 Arb),<-(proj2 Arb U),U,V. reflexivity. }
   assert (X:FetchLine.instruction old i=x).
   { unfold old. rewrite (Sequential.instruction _ _ _ _ i P J).
     exact (eq_sym (proj2 (PipelineWidth.instruction _ _ _ _ L N E))). }
   unfold GprAddr.rd. rewrite X,R,Acc.
   destruct raw as [Instr Gate].
   pose proof (PipelineLoadAddress.selected st x Instr Gate K) as Z. destruct (RdLookup.source st x);congruence.
Qed.
Theorem registers n:(67<=n<=68)%nat -> PhysicalEvent.passes st n.
Proof.
 intro B. refine (GprAddr.on_trace _ _ _ _ L n B _). intro.
 destruct address as [X Z]. apply GprPositive.needs. exact (eq_trans X (eq_sym Z)).
Qed.
Import PipelineLoadWrite.
Lemma result : UValue.write st x (Capture.prior old i pc pc_in)=data st (LoadHistory.key x).
Proof.
 destruct raw as [Instr Gate].
 assert (O:LoadHistory.key x mod 128=3).
 { unfold LoadHistory.loads in K. rewrite !orb_true_iff,!Z.eqb_eq in K.
   destruct K as [<-|[<-|[<-|[<-| <-]]]];reflexivity. }
 pose proof (StqFastTypeStore.load_opcode _ K) as X.
 unfold UValue.write. rewrite X. cbn [orb Z.eqb].
 unfold RdLookup.source. rewrite Instr in O,X |- *.
 rewrite (pick_load st RdPlan.rows verified O X Gate). unfold data.
 destruct (choose _ _);reflexivity.
Qed.
Theorem commit : GprCommit.contract s j i <-> value env s j.
Proof.
 destruct (address) as [B R]. fold old st i x in B,R.
 unfold GprCommit.contract. cbv zeta. fold old st. rewrite R,B.
 assert (X:FetchLine.instruction old i=x).
 { unfold old. rewrite (Sequential.instruction _ _ _ _ i (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))).
   exact (eq_sym (proj2 (PipelineWidth.instruction _ _ _ _ L N E))). }
 rewrite X,result. unfold value. tauto.
Qed.
Theorem data:PhysicalEvent.passes st 69 <-> value env s j.
Proof.
 rewrite <-commit. unfold i. rewrite (GprCommit.equivalent _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)).
 destruct address as [A B]. pose proof (eq_trans A (eq_sym B)) as D.
 split.
 - intro P. exact (conj (GprPositive.needs _ _ _ _ D) (conj (GprPositive.needs _ _ _ _ D)
     (PipelineGprReverse.needs _ _ _ _ L E P))).
 - intros (_&_&G). exact (GprData.on_trace _ _ _ _ 69 L ltac:(lia) (fun _=>G)).
Qed.
End Report.
End PipelineLoadFlushPorts.
