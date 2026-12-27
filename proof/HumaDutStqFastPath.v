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
From Huma Require Import HumaDutStqDataPrf HumaDutStqDataSelect HumaDutReadZero
  HumaDutArb HumaDutArbGate HumaDutArbMerge HumaDutArbMarks HumaDutArbEnable.
Import ReadZero Arb StqDataSelect.
From Huma Require Import HumaDutStqDataPath HumaDutReadRoute.
Import StqDataPath ArbMarks.
From Huma Require Import HumaDutStqDataStage HumaDutStqDataSource HumaDutStqDataForward HumaDutStqDataMerge HumaDutStqDataIssue
 HumaDutStqDataLive HumaDutStqDataProducer HumaDutStqDataResolve HumaDutArbReplay.
Import StqDataMerge StqDataForward.
From Huma Require Import HumaDutArbHistory HumaDutPrf HumaDutPrfBank HumaDutStqDataWitness.
From Huma Require Import HumaDutArbInteger HumaDutArbResults HumaDutArbExec HumaDutArbIssue
  HumaDutWbRob HumaDutWbRobPacket HumaDutWbRobExclusive HumaDutWbRobReply
  HumaDutStqDataTag HumaDutStqDataMatchTag HumaDutStqDataVersion.
Import LoadLogic.
From Huma Require Import HumaDutStqFastGate HumaDutStqFastDiv HumaDutExMulResult
 HumaDutExAluPath0 HumaDutExAluPath1 HumaDutExAluPath2 HumaDutExAluPath3 HumaDutExAluPath4 HumaDutExAluPath5.
From Huma Require Import HumaDutStqFastCsr.
Module StqFastPath.
Import StqFastGate.
Inductive connects (st:State) : producer -> Z -> Z -> Prop :=
| Alu5 : connects st (feed 16) 53237 53454
| Alu4 : connects st (feed 17) 53232 53451
| Alu3 : flag st 56890=false -> connects st (feed 18) 53226 53447
| Div1 : connects st (feed 19) 53226 53447
| Alu2 : flag st 56756=false -> connects st (feed 20) 53218 53444
| Mul2 : connects st (feed 21) 53218 53444
| Alu1 : flag st 56811=false -> connects st (feed 22) 53210 53440
| Div0 : connects st (feed 23) 53210 53440
| Csr : StqFastCsr.chosen st=false -> connects st (feed 24) 53201 53437
| Alu0 : flag st 56672=false -> connects st (feed 25) 53201 53437
| Mul0 : connects st (feed 26) 53201 53437
.
Lemma projection d st c n m tag : observed d st -> connects st c n m -> StqDataMerge.hit st tag c=true ->
 word st m = StqDataMerge.read st 32 (x c) /\ StqWrite.cut (word st n) 146 7 = pick st 7 (a c).
Proof.
 intros H P. destruct P;intro G.
 - destruct (path5 _ _ H (grant16 _ _ _ H G)) as (X & Y & _). exact (conj X Y).
 - destruct (path4 _ _ H (grant17 _ _ _ H G)) as (X & Y & _). exact (conj X Y).
 - destruct (path3 _ _ H (grant18 _ _ _ H G) ltac:(assumption)) as (X & Y & _). exact (conj X Y).
 - exact (StqFastDiv.div1 _ _ H (grant19 _ _ _ H G)).
 - destruct (path2 _ _ H (grant20 _ _ _ H G) ltac:(assumption)) as (X & Y & _). exact (conj X Y).
 - exact (ExMulResult.route2 _ _ H (grant21 _ _ _ H G)).
 - destruct (path1 _ _ H (grant22 _ _ _ H G) ltac:(assumption)) as (X & Y & _). exact (conj X Y).
 - exact (StqFastDiv.div0 _ _ H (grant23 _ _ _ H G)).
 - exact (proj1 (StqFastCsr.hit _ _ _ H ltac:(assumption) G)).
 - destruct (path0 _ _ H (grant25 _ _ _ H G) ltac:(assumption)) as (X & Y & _). exact (conj X Y).
 - exact (ExMulResult.route0 _ _ H (grant26 _ _ _ H G)).
Qed.
Lemma packet d st c tag w l r : observed d st -> In (w,(l,r)) WbRob.mapping ->
 connects st c (ReadZero.id (WbRob.packet w)) (ReadZero.id (ArbExec.result r)) ->
 StqDataMerge.hit st tag c = true ->
 WbRob.regtag st w = tag /\ StqDataMerge.read st 32 (x c) = ArbInteger.result st r.
Proof.
 intros H M C G.
 destruct (WbRob.wiring _ _ _ M) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Link & _).
 pose proof (ArbExec.path d st l r H Link) as E. rewrite (ArbInteger.selected d st H r) in E.
 destruct (projection _ _ _ _ _ _ H C G) as [X Y].
 change (WbRob.regtag st w = pick st 7 (a c)) in Y.
 unfold StqDataMerge.hit in G. apply andb_true_iff in G as [_ G]. apply Z.eqb_eq in G.
 split;[exact (eq_trans Y G)|exact (eq_trans (eq_sym X) E)].
Qed.
End StqFastPath.
