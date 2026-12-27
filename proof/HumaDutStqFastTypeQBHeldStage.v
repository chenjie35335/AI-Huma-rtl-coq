From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExMulProducer HumaDutExMulRetire
 HumaDutStatusBits HumaDutArbHistory HumaDutGprData HumaDutFetchLine HumaDutCsrEvent.
From Huma Require Import HumaDutExAluEnable HumaDutExAluIssue HumaDutExAluGpr HumaDutExMulPermit
 HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask HumaDutExAluPath3 HumaDutExAluExecute3.
From Huma Require Import HumaDutExAluDispatch0 HumaDutExAluDispatch1 HumaDutExAluDispatch2 HumaDutExAluDispatch3
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul .
From Huma Require Import HumaDutExAluDispatch4 HumaDutExAluDispatch5 HumaDutStqFastTypeQBHeldFeedback HumaDutStqFastTypeQBHeldFirst HumaDutStqFastTypeQBHeldClass HumaDutStqFastTypeQBHeldSlice HumaDutCsrPathRowIssue HumaDutCsrPathRowLaunch HumaDutGprIqLayout HumaDutStqDataReg HumaDutStqFastTypeQBHeldDest HumaDutWbRob HumaDutWbRobPacket HumaDutWbRobRetained.

From Huma Require Import HumaDutStqFastTypeQBHeldRegister HumaDutWbRobCommit.
From Huma Require Import HumaDutPipelineSlotTrace.
Module StqFastTypeQBHeldStage.
Import ExMulMask ExMulCapture ExAluEnable StqFastTypeQBHeldFeedback.
Definition setup p :=
  proper 5 (typ p) /\ atwidth (issue p) 1 /\ atwidth (held p) 1 /\
  atwidth (valid p) 1 /\ atwidth (overlap p) 1 /\ atwidth (enable p) 1 /\
  atwidth (type_ok p) 1 /\
  drives (fire p) 1 (la (op (issue p)) (op (type_ok p))) /\
  drives (nxt p) 1 (VExprBinOp VBinLOr (op (held p)) (op (fire p))) /\
  drives (enable p) 1 (keep 1 (op (nxt p))) /\
  Capture.ff 1 (direct (valid p) 1) (direct (enable p) 1) /\
  drives (kill p) 1 (la (node 236994) (op (overlap p))) /\
  drives (live p) 1 (la (op (valid p)) (node 53168)) /\
  drives (notkill p) 1 (VExprUniOp VUniNot (op (kill p))) /\
  drives (en p) 1 (la (op (live p)) (op (notkill p))).

Lemma first d st p : observed d st -> setup p -> flag st (id (fire p))=true ->
 flag st (id (issue p))=true.
Proof.
 intros H (_&J&_&_&_&_&T&F&_) E. exact (proj1 (high _ _ H _ _ _ F J T E)).
Qed.
Lemma live d st p : observed d st -> setup p -> flag st (id (en p))=true ->
 flag st (id (valid p))=true.
Proof.
 intros H (_&_&_&V&_&_&_&_&_&_&_&_&Y&G&A).
 exact (enabled _ _ H _ _ _ (L 53168 288 67) _ A (width_of _ _ _ Y)
    (width_of _ _ _ G) Y V ltac:(vm_compute;auto)).
Qed.
Definition holds p block :=
 atwidth block 1 /\ drives (held p) 1 (la (op (en p)) (op block)).
Definition circuit l p path f t r block :=
 setup p /\ holds p block /\ id (issue p)=CsrPathRowLaunch.emit l /\
 ExMulDispatch.checked path /\ ExMulIssue.chosen (ExMulDispatch.pack path) (fire p) f t /\
 StqFastTypeQBHeldRegister.tied path f t r (GprIqLayout.arg l) 19 19 /\
 StqFastTypeQBHeldRegister.tied path f t (ExMulDispatch.dest path) (GprIqLayout.arg l) 184 158.
Lemma reset init env s k p :
 DutTrace.legal init env s (S k) -> DutTrace.signal (env k) reset_n_id 1 0 ->
 setup p -> flag (fst(s(S k))) (id (valid p))=false.
Proof.
 intros L R (_&_&_&_&_&M&_&_&C&D&F&_).
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [O U]].
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [X Y]]].
 set (st:=fst(s k)) in *.
 assert (I : rd d st 2 = value 1 (Z.b2z false)) by exact (eq_trans (X _ _ _ Retire.reset_row) (proj2 R)).
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ C)) as A.
 pose proof (masked_value d st H _ 1 _ false (Z.b2z (flag st (id (nxt p)))) D ltac:(lia)
   ltac:(destruct (flag st (id (nxt p)));cbn;lia) I A) as V.
 pose proof (Capture.capture _ _ _ O U _ _ _ F) as Q.
 change (word (fst(s(S k))) (id (valid p))=word st (id (enable p))) in Q.
 rewrite (proj1 (typed _ _ H _ _ _ _ M)) in V. unfold flag. rewrite Q. unfold word. rewrite V. reflexivity.
Qed.
Lemma replay st after p block :
 PrfEdge.timing st after -> setup p -> holds p block ->
 flag after (id (valid p))=true ->
 flag st (id (fire p))=false -> flag st (id (valid p))=true /\ flag st (id (held p))=true.
Proof.
 intros T (_&_&W&V&_&M&_&B&C&D&F&_&Y&G&A) [X Z] E Q.
 rewrite (captured _ _ _ _ T F) in E.
 destruct T as (d&a&H&_&R&_).
 rewrite (validity _ _ H _ _ M (width_of _ _ _ C) D R) in E.
 destruct (split_or _ _ H _ _ _ C W (width_of _ _ _ B) E) as [E0|E0];[|congruence].
 split;[|exact E0]. pose proof (proj1 (high _ _ H _ _ _ Z (width_of _ _ _ A) X E0)) as U.
 exact (enabled _ _ H _ _ _ (L 53168 288 67) _ A (width_of _ _ _ Y)
    (width_of _ _ _ G) Y V ltac:(vm_compute;auto) U).
Qed.
Lemma launch init env s j l p path f t r block :
 DutTrace.legal init env s j -> (0<j)%nat -> circuit l p path f t r block ->
 flag (fst(s j)) (id (valid p))=true ->
 exists k,(0<k<j)%nat /\ flag (fst(s k)) (CsrPathRowLaunch.emit l)=true /\
 word (fst(s j)) (id r)=CsrPathRowIssue.tag (fst(s k)) l /\
 word (fst(s j)) (id (ExMulDispatch.dest path))=StqFastTypeQBHeldDest.dest (fst(s k)) l /\
 (forall q,(k<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) /\
 flag (fst(s k)) (id (fire p))=true /\
 (forall q,(k<q<j)%nat -> flag (fst(s q)) (id (fire p))=false /\ flag (fst(s q)) (id (held p))=true).
Proof.
 intros L J C E.
 unshelve refine (let H:=PipelineSlotTrace.trace (DutTrace.legal init env s)
    (fun q=>flag (fst(s q)) (id (valid p))) (fun q=>flag (fst(s q)) (id (fire p)))
    (fun q=>flag (fst(s q)) PhysicalGuard.running=true)
    (fun k=>flag (fst(s k)) (CsrPathRowLaunch.emit l)=true /\ flag (fst(s k)) (id (fire p))=true)
    (fun q=>flag (fst(s q)) (id (fire p))=false /\ flag (fst(s q)) (id (held p))=true)
    (fun k q=>word (fst(s q)) (id r)=CsrPathRowIssue.tag (fst(s k)) l /\
       word (fst(s q)) (id (ExMulDispatch.dest path))=StqFastTypeQBHeldDest.dest (fst(s k)) l)
    (DutEdge.previous init env s) _ j L J E in _).
 2: (destruct H as (k&K&[F P]&[Y V]&R&G);exists k;exact (conj K (conj F (conj Y (conj V (conj R (conj P G))))))).
 clear E L J j. intros j L E. unfold PipelineSlotTrace.update.
 pose proof (DutEdge.previous _ _ _ _ L) as U.
 destruct C as (W&B&M&D&Q&Z&X).
 destruct (StqFastTypeQBHeldFirst.cases _ _ _ _ U) as [A|[O A]].
 - rewrite (reset _ _ _ _ _ L A W) in E. discriminate.
 - pose proof (PrfEdge.running _ _ _ _ L A) as T.
   pose proof (WbRobCommit.running _ _ _ _ U A) as R.
   pose proof (StqFastTypeQBHeldRegister.latched _ _ _ _ _ _ T D Q _ _ _ _ Z) as Y.
   pose proof (StqFastTypeQBHeldRegister.latched _ _ _ _ _ _ T D Q _ _ _ _ X) as V.
   split;[exact O|]. split;[exact R|].
   destruct (flag (fst(s j)) (id (fire p))) eqn:P.
   + left. split;[reflexivity|]. split;[split;[|reflexivity]|exact (conj Y V)].
     destruct (Frame.at_edge _ _ _ _ U) as [d H]. rewrite <-M. exact (first _ _ _ H W P).
   + right. split;[reflexivity|]. destruct (replay _ _ _ _ T W B E P) as [E0 E1].
     split;[exact E0|]. split;[exact (conj eq_refl E1)|]. intros k G. rewrite Y,V. exact G.
Qed.
End StqFastTypeQBHeldStage.
