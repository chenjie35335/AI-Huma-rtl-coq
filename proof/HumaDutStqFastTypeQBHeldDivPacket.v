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

From Huma Require Import HumaDivControl HumaDutExDivTag HumaDutExDivBus HumaDutExDivSign HumaDutExDivTrace
 HumaDutStqFastTypeQBHeldDiv HumaDutExDivLoad HumaDutStqFastTypeQBHeldOneIssue HumaDutWbRobCommit.

From Huma Require Import HumaDutStqFastTypeQBHeldDivTrack HumaDutExDivWin.
Module StqFastTypeQBHeldDivPacket.
Import ExDiv ExDivSign ExDivTag ExDivBus WbRobRetained.
Lemma fields d st c a p w : observed d st -> ExDivBus.wired c p w -> ExDivWin.priority c a ->
 sel st (done c)=true ->
 read_field st w 101 7=word st (id (rob p)) /\ read_field st w 146 7=word st (id (dest p)).
Proof.
 intros H W P C. unfold read_field. rewrite (packed_correct _ _ H _ _ _ _ W P C).
 split.
 - destruct W as (T & D & B & R & _). unfold frame.
   do 4 (rewrite StqWrite.cut_split by lia; cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont]).
   rewrite StqWrite.cut_zero by lia. apply Z.mod_small. exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ R)).
 - exact (upper_field _ _ H _ _ _ 1 7 (ExDivSign.direct (dest p) 7) W ltac:(lia) ltac:(lia) ltac:(lia) eq_refl).
Qed.
Lemma result init env s j c a p k w : DutTrace.legal init env s j -> (0<j)%nat ->
 checks c -> ExDivTag.valid c p k -> ExDivBus.wired c p w -> ExDivWin.priority c a ->
 sel (fst(s j)) (done c)=true ->
 exists q,(0<q<j)%nat /\ sel (fst(s q)) (en c)=true /\
 read_field (fst(s j)) w 101 7=word (fst(s q)) (id (arg (index k))) /\
 read_field (fst(s j)) w 146 7=word (fst(s q)) (id (arg (dest_reg k))) /\
 (forall x,(q<=x<j)%nat -> flag (fst(s x)) PhysicalGuard.running=true).
Proof.
 intros L J C V W P D.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (fields _ _ _ _ _ _ H W P D) as [A B]. rewrite A,B.
 refine (StqFastTypeQBHeldDivTrack.held c p k C V _ _ _ _ L J _).
 destruct (flag (fst(s j)) (id (busy c))) eqn:M;[exact M|].
 unfold sel in D. rewrite (StqFastTypeQBHeldDiv.spent _ _ c H C M) in D. discriminate.
Qed.
End StqFastTypeQBHeldDivPacket.
