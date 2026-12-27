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
From Huma Require Import HumaDutStqFastTypeQBHeldLaunch HumaDutStqFastTypeQBHeldRegister HumaDutExAluArb HumaDutExAluWinner HumaDutExAluPath0 HumaDutExAluPath1 HumaDutExAluPath2 HumaDutExAluPath3 HumaDutExAluPath4 HumaDutExAluPath5.

From Huma Require Import HumaDutStqFastTypeQBHeldPacketRoute HumaDutStqFastTypeQBFwdSend.
Module StqFastTypeQBHeldSelectAlu.
Import StqFastTypeQBHeldPacketRoute StqFastTypeQBHeldLaunch.
Definition win l:=StqFastTypeQBFwdSend.win (5-l).
Definition selected st l := match l with
 | O => flag st 56672=false /\ (flag st 52768=false \/ flag st 52753=true)
 | 1%nat=>flag st 56811=false |2%nat=>flag st 56756=false
 | 3%nat=>flag st 56890=false | _=>True end.
Definition fire l:=nth l [52756;52813;52849;52886;52907;52928] 0.
Definition held l:=nth l [52758;52815;52851;52888;52909;52930] 0.
Definition done st l:=WbRob.enabled st (win l)=true /\ selected st l.
Definition picked st l := exists p path f t r block, circuit l p path f t r block /\
 id (ExAluEnable.fire p)=fire l /\ id (ExAluEnable.held p)=held l /\
 flag st (id (ExAluEnable.en p))=true /\
 WbRob.rob_idx st (win l)=word st (id r) /\
 WbRob.regtag st (win l)=word st (id (ExMulDispatch.dest path)).
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma live w l r :
 In (w,(l,r)) WbRob.mapping -> WbRobPacket.sent st w=true ->
 flag st (id (WbRob.live w))=true.
Proof.
 intros M S. destruct (WbRob.wiring _ _ _ M) as (_&_&V&U&C&_).
 pose proof (tap_bit d st H _ _ _ V) as X.
 assert (G : PhysicalGuard.read d st (id (WbRob.unblocked w)) true).
 { apply (compute d st H _ _ _ _ _ _ U). reflexivity. }
 unfold WbRobPacket.sent,WbRob.enabled in S. rewrite (ReadRoute.bit_value _ _ _ _
   (gate_and _ _ H _ _ _ _ _ _ _ C X G)),!andb_true_iff in S. exact (proj1 (proj2 (proj1 S))).
Qed.
Lemma dual k x y :
 drives k 1 (VExprUniOp VUniOr (join 2 1 (op x) (op y))) ->
 atwidth x 1 -> atwidth y 1 ->
 flag st (id k)=true -> flag st (id y)=false -> flag st (id x)=true.
Proof.
 intros D A B T V. destruct (flag st (id x)) eqn:E;[reflexivity|].
 pose proof (tap_bit _ _ H _ _ _ A) as X. pose proof (tap_bit _ _ H _ _ _ B) as Y.
 rewrite E in X. rewrite V in Y.
 assert (Q:PhysicalGuard.read d st (id k) false).
 { apply (compute _ _ H _ _ _ _ _ _ D). unfold ev,op,join,node,RV.resize,RV.cast. cbn [evalExpr].
   unfold PhysicalGuard.read in X,Y. rewrite X,Y. reflexivity. }
 now rewrite (ReadRoute.bit_value _ _ _ _ Q) in T.
Qed.
Lemma triple :
 flag st 53196=true -> selected st O -> flag st 52753=true.
Proof.
 intros T [V [E|E]];[|exact E]. destruct (flag st 52753) eqn:F;[reflexivity|].
 pose proof (tap_bit _ _ H 52768 296 94 ltac:(vm_compute;auto)) as X.
 pose proof (tap_bit _ _ H 52753 296 93 ltac:(vm_compute;auto)) as Y.
 pose proof (tap_bit _ _ H 56672 339 143 ltac:(vm_compute;auto)) as Z.
 rewrite E in X. rewrite F in Y. rewrite V in Z.
 assert (Q:PhysicalGuard.read d st 53196 false).
 { apply (compute _ _ H 53196 1 343 2 (VExprUniOp VUniOr
     (join 3 2 (node 52768) (join 2 1 (node 52753) (node 56672)))) _ ltac:(vm_compute;reflexivity)).
   unfold ev,op,join,node,RV.resize,RV.cast. cbn [evalExpr].
   unfold PhysicalGuard.read in X,Y,Z. rewrite X,Y,Z. reflexivity. }
 now rewrite (ReadRoute.bit_value _ _ _ _ Q) in T.
Qed.
Lemma path l : (l<6)%nat -> flag st (id (WbRob.live (win l)))=true ->
 selected st l -> picked st l.
Proof.
 intros B A C. destruct l as [|[|[|[|[|[|l]]]]]];try lia.
 - pose proof (triple A C) as E. destruct (packet0 _ _ H E (proj1 C)) as [X Y].
   exact (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _
      (conj wired0 (conj eq_refl (conj eq_refl (conj E (conj X Y))))))))))).
 - pose proof (dual (L 53207 322 699) (L 52804 296 96) (L 56811 315 301) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A C) as E.
   destruct (packet1 _ _ H E C) as [X Y].
   exact (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _
      (conj wired1 (conj eq_refl (conj eq_refl (conj E (conj X Y))))))))))).
 - pose proof (dual (L 53215 343 5) (L 52840 296 98) (L 56756 339 154) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A C) as E.
   destruct (packet2 _ _ H E C) as [X Y].
   exact (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _
      (conj wired2 (conj eq_refl (conj eq_refl (conj E (conj X Y))))))))))).
 - pose proof (dual (L 53223 322 703) (L 52877 296 100) (L 56890 315 304) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A C) as E.
   destruct (packet3 _ _ H E C) as [X Y].
   exact (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _
      (conj wired3 (conj eq_refl (conj eq_refl (conj E (conj X Y))))))))))).
 - pose proof A as E.
   destruct (packet4 _ _ H E) as [X Y].
   exact (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _
      (conj wired4 (conj eq_refl (conj eq_refl (conj E (conj X Y))))))))))).
 - pose proof A as E.
   destruct (packet5 _ _ H E) as [X Y].
   exact (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _
      (conj wired5 (conj eq_refl (conj eq_refl (conj E (conj X Y))))))))))).
Qed.
End Logic.
End StqFastTypeQBHeldSelectAlu.
