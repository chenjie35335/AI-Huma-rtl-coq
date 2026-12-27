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

Module StqFastTypeQBHeldRegister.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits StqFastTypeQBHeldSlice.
(* A constant field may lie subfield a wider slice of a dispatch packet. *)
Fixpoint subfield t o w k a : Prop :=
 match t with
 | Pin v p => 0<=o /\ 0<w /\ o+w<=v /\ Bus.key p=k /\
    match Bus.offset p with Some b=>a=b+o | None=>a=o end
 | Lit _ _=>False
 | Cat x y => if o <? width y then subfield y o w k a else subfield x (o-width y) w k a
 end.
Lemma project st t o w k a :
 valid t -> subfield t o w k a ->
 0<=o /\ 0<w /\ o+w<=width t /\ StqWrite.cut (data st t) o w=StqWrite.cut (word st k) a w.
Proof.
 induction t as [v p|v z|x I y J] in o |- *;cbn [valid subfield width data];[|contradiction|].
 - intros [_ [_ Y]] (A&B&C&<-&D). split;[exact A|]. split;[exact B|]. split;[exact C|].
   unfold pick. destruct (Bus.offset p) as [b|];subst a;[apply StqDataReg.nested;lia|reflexivity].
 - intros (P&Q&A&B) F. destruct (o <? width y) eqn:E.
   + destruct (J o B F) as (U&V&X&Y).
     split;[lia|]. split;[lia|]. split;[lia|].
     rewrite StqWrite.cut_split,E by lia. exact Y.
   + destruct (I _ A F) as (U&V&X&Y).
     split;[lia|]. split;[lia|]. split;[lia|].
     rewrite StqWrite.cut_split,E by lia. exact Y.
Qed.
Definition tied p f t k b o a :=
 found t o 7 (id k) /\ subfield f o 7 b a /\ (o=19 \/ o=184) /\
 Capture.ff 7 (direct k 7) (ReadZero.t (load p) 257 o).
Lemma low x m : field (cleared x m) 19 7 = field x 19 7.
Proof.
 unfold cleared. change field with StqWrite.cut. rewrite !StqWrite.cut_split by lia.
 cbn [Z.ltb]. pose proof (StqDataReg.nested x 0 26 19 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Q. exact Q.
Qed.
Lemma latched st after p t f q :
 PrfEdge.timing st after -> ExMulDispatch.checked p ->
 ExMulIssue.chosen (pack p) q f t ->
 forall k b o a,tied p f t k b o a -> word after (id k)=
 if flag st (id q) then StqWrite.cut (word st b) a 7 else word st (id k).
Proof.
 intros (d & a & H & _ & R & J & U) (T & L & M & _) (X&Y&A&B&C&D&E).
 pose proof (ExMulMask.payload _ _ H _ A) as P. rewrite X in P.
 pose proof (ExMulMask.payload _ _ H _ B) as Q. rewrite Y in Q.
 pose proof (tap_bit _ _ H _ _ _ D) as G.
 pose proof (ExMulWinner.read_word _ _ H _ _ _ C
    (LoadLogic.mux _ _ H _ _ _ 257 _ _ _ _ _ _ E ltac:(lia) G P Q)) as Z.
 change (word st (id (pack p))=if flag st (id q) then data st f else data st t) in Z.
 destruct (ExMulMask.payload _ _ H _ T) as [O V].
 assert (S:rd d st (id (load p)) = value 257 (cleared (word st (id (pack p))) (word st (id (mask p))))).
 { exact (masked_value _ _ H _ 257 _ true _ M ltac:(lia) O R V). }
 rewrite (proj1 (typed _ _ H _ _ _ _ L)) in S.
 assert (D0:word st (id (load p)) = cleared (word st (id (pack p))) (word st (id (mask p)))).
 { unfold word at 1. rewrite S. reflexivity. }

 intros k b o i (B0&I0&W0&K).
 pose proof (Capture.capture _ _ _ J U _ _ _ K) as K0.
 change (word after (id k)=field (word st (id (load p))) o 7) in K0.
 assert (X0:forall v m,field (cleared v m) o 7=field v o 7).
 { intros v m. destruct W0 as [->| ->];[apply low|apply high;lia]. }
 rewrite K0,D0,X0,Z. destruct (flag st (id q)).
 - exact (proj2 (proj2 (proj2 (project _ _ _ _ _ _ A I0)))).
 - exact (proj2 (proj2 (proj2 (StqFastTypeQBHeldSlice.project _ _ _ _ _ _ H B B0)))).
Qed.
End StqFastTypeQBHeldRegister.
