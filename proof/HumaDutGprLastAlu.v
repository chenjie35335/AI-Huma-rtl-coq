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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge HumaDutEdgeRetire
 HumaDutReadLanes.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank
 HumaDutPrfPort HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.

From Huma Require Import HumaDutPc HumaDutArb HumaDutArbResults HumaDutPrfWriter.
From Huma Require Import HumaDutMatchDispatch.
From Huma Require Import HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite.
From Huma Require Import HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutWb.
From Huma Require Import HumaDutGprPermitPins HumaDutMatchRoutes HumaDutReclaim HumaDutArbKill
 HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.






From Huma Require Import HumaDutResultRd HumaDutLoadDecode.
From Huma Require Import HumaDutFetchLine HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutCsrEvent HumaDutRobMask.
From Huma Require Import HumaDutLdEnable HumaDutLdStep HumaDutWbRobExclusive HumaDutArbIssue
 HumaDutArbExec HumaDutArbInteger HumaDutArbKill.
From Huma Require Import HumaDutStatusBits HumaDutExAlu HumaDutExAluDecodeBus.
From Huma Require Import HumaDutExAluUnit0 HumaDutExAluPath0 HumaDutExAluDecoder0.
From Huma Require Import HumaDutExAluUnit1 HumaDutExAluPath1 HumaDutExAluDecoder1.
From Huma Require Import HumaDutExAluUnit2 HumaDutExAluPath2 HumaDutExAluDecoder2.
From Huma Require Import HumaDutExAluUnit3 HumaDutExAluPath3 HumaDutExAluDecoder3.
From Huma Require Import HumaDutExAluUnit4 HumaDutExAluPath4 HumaDutExAluDecoder4.
From Huma Require Import HumaDutExAluUnit5 HumaDutExAluPath5 HumaDutExAluDecoder5.
Module GprLastAlu.
Inductive execution (st:State) (c:ExAlu.kind) (x y:Z) : Z -> Prop :=
| unit0 : flag st 52753=true -> flag st 56672=false -> 
  ExAluDecodeBus.issued st u0 ExAluDecoder0.circuit c ->
  word st 236581=x -> word st 236583=y -> execution st c x y 53437
| unit1 : flag st 52804=true -> flag st 56811=false -> 
  ExAluDecodeBus.issued st u1 ExAluDecoder1.circuit c ->
  word st 236755=x -> word st 236757=y -> execution st c x y 53440
| unit2 : flag st 52840=true -> flag st 56756=false -> 
  ExAluDecodeBus.issued st u2 ExAluDecoder2.circuit c ->
  word st 236813=x -> word st 236815=y -> execution st c x y 53444
| unit3 : flag st 52877=true -> flag st 56890=false -> 
  ExAluDecodeBus.issued st u3 ExAluDecoder3.circuit c ->
  word st 236871=x -> word st 236873=y -> execution st c x y 53447
| unit4 : flag st 52898=true -> 
  ExAluDecodeBus.issued st u4 ExAluDecoder4.circuit c ->
  word st 236900=x -> word st 236902=y -> execution st c x y 53451
| unit5 : flag st 52919=true -> 
  ExAluDecodeBus.issued st u5 ExAluDecoder5.circuit c ->
  word st 236291=x -> word st 236293=y -> execution st c x y 53454.
Lemma result d st c x y j : observed d st -> Bus.routed d st ->
  execution st c x y j -> word st j = ExAlu.result c x y.
Proof.
  intros H I E. destruct E as [M N D X Y|M N D X Y|M N D X Y|M N D X Y|M D X Y|M D X Y].
  - rewrite (proj1 (path0 _ _ H M N)),(output0 _ _ c H I (ExAluDecoder0.decoded d st c H D)),X,Y. reflexivity.
  - rewrite (proj1 (path1 _ _ H M N)),(output1 _ _ c H I (ExAluDecoder1.decoded d st c H D)),X,Y. reflexivity.
  - rewrite (proj1 (path2 _ _ H M N)),(output2 _ _ c H I (ExAluDecoder2.decoded d st c H D)),X,Y. reflexivity.
  - rewrite (proj1 (path3 _ _ H M N)),(output3 _ _ c H I (ExAluDecoder3.decoded d st c H D)),X,Y. reflexivity.
  - rewrite (proj1 (path4 _ _ H M)),(output4 _ _ c H I (ExAluDecoder4.decoded d st c H D)),X,Y. reflexivity.
  - rewrite (proj1 (path5 _ _ H M)),(output5 _ _ c H I (ExAluDecoder5.decoded d st c H D)),X,Y. reflexivity.
Qed.
Definition selected st a c x y :=
 forall l r, In (l,r) (List.combine ArbIssue.lanes ArbExec.routes) ->
 ArbResults.hit st a l r=true -> execution st c x y (id (ArbExec.result r)).
Lemma linked l r ls rs : Forall2 ArbExec.linked ls rs ->
  In (l,r) (List.combine ls rs) -> ArbExec.linked l r.
Proof.
  intro F. induction F;[contradiction|]. intros [E|I];[inversion E;subst;assumption|auto].
Qed.
Lemma merge xs z : xs<>[] -> (forall a, In a xs -> a=z) -> fold_right Z.lor 0 xs=z.
Proof.
  induction xs as [|x xs IH];intros N E;[contradiction|].
  cbn [fold_right]. rewrite (E x (or_introl eq_refl)).
  destruct xs as [|v vs];[apply Z.lor_0_r|].
  rewrite IH;[apply Z.lor_diag|discriminate|intros a I;apply E;right;exact I].
Qed.
Lemma value d st a c x y : observed d st -> Bus.routed d st ->
  ArbResults.results st a<>[] -> selected st a c x y ->
  fold_right Z.lor 0 (ArbResults.results st a) = ExAlu.result c x y.
Proof.
  intros H I N S. apply merge;[exact N|]. intros z Z.
  destruct (WbRobExclusive.from_lane st a ArbIssue.lanes ArbExec.routes z Z) as (l & r & M & T & ->).
  rewrite <- (ArbInteger.selected _ _ H r),<- (ArbExec.path _ _ _ _ H (linked _ _ _ _ ArbExec.routes_checked M)).
  exact (result _ _ _ _ _ _ H I (S _ _ M T)).
Qed.
End GprLastAlu.
