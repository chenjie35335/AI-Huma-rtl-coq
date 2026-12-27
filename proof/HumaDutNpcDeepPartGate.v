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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutExAluPath0 HumaDutExAluPath1 HumaDutExAluPath2 HumaDutExAluPath3
 HumaDutExMulWinner HumaDutExMulResult HumaDutStatusBits HumaDutExAluArb HumaDutCsrPathResult
 HumaDutExDivWin HumaDutExDivBus.
From Huma Require Import HumaDutNpcDeepPartChoice HumaDutNpcDeepPartHold HumaDutNpcDeepPartType HumaDutNpcDeepPartSlots.
Module NpcDeepPartGate.
Import ReadZero NpcDeepPartChoice NpcDeepGate NpcDeepPartSlots.
Section Gates.
Variables d st:State.
Hypothesis H:observed d st.
Lemma quiet p a b c :
 let u:=t p 193 108 in proper 5 u ->
 drives a 1 (VExprUniOp VUniNot (tap_expr 5 u)) ->
 drives b 1 (VExprBinOp VBinEq (tap_expr 5 u) (RV.lit 5 2)) ->
 drives c 1 (VExprBinOp VBinBOr (op a) (op b)) ->
 nonbranch (tag st (id p)) -> flag st (id c)=false.
Proof.
  intros u T K G P [N M].
  change (pick st 5 u<>0) in N. change (pick st 5 u<>2) in M.
  destruct (good_tap d st H 5 _ ltac:(lia) T) as [X Y].
  set (x:=pick st 5 u) in *.
  assert (A:PhysicalGuard.read d st (id a) false).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ K).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in Y. rewrite Y.
    change (value 1 (Z.land ((Z.b2z ((x mod 2^5) =? 0) mod 2) mod 2) 1) = value 1 0).
    rewrite (Z.mod_small _ _ X), (proj2 (Z.eqb_neq _ _) N). reflexivity. }
  assert (B:PhysicalGuard.read d st (id b) false).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ G).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in Y. rewrite Y.
    change (value 1 (Z.land ((Z.b2z ((x mod 2^5) =? 2) mod 2) mod 2) 1) = value 1 0).
    rewrite (Z.mod_small _ _ X), (proj2 (Z.eqb_neq _ _) M). reflexivity. }
  exact (ReadRoute.bit_value _ _ _ _ (gate_or _ _ H _ _ _ _ _ _ _ P A B)).
Qed.

Lemma pair a b any done r :
 atwidth a 1 -> atwidth b 1 -> atwidth r 1 ->
 drives any 1 (VExprUniOp VUniOr (join 2 1 (op a) (op b))) ->
 drives done 1 (VExprBinOp VBinBAnd (op any) (op r)) ->
 flag st (id done)=true -> flag st (id a)=false -> flag st (id b)=false -> False.
Proof.
 intros X Y Z D T W A B.
 pose proof (tap_bit _ _ H _ _ _ X) as V. rewrite A in V.
 pose proof (tap_bit _ _ H _ _ _ Y) as U. rewrite B in U.
 pose proof (join_value d st 1 1 (op a) (op b) 0 0 ltac:(lia) ltac:(lia) V U) as Q.
 change (ev d st (join 2 1 (op a) (op b))=value 2 0) in Q.
 assert (F:PhysicalGuard.read d st (id any) false).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ D).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite Q. reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ (gate_and _ _ H _ _ _ _ _ _ _ T F (tap_bit _ _ H _ _ _ Z))) in W. discriminate.
Qed.
Lemma triple : flag st 57471=true -> flag st 52768=false -> flag st 52753=false -> flag st 56672=false -> False.
Proof.
 intros W Y0 A C. pose proof (tap_bit _ _ H 52753 296 93 ltac:(vm_compute;auto)) as V. rewrite A in V.
 pose proof (tap_bit _ _ H 56672 339 143 ltac:(vm_compute;auto)) as X. rewrite C in X.
 pose proof (tap_bit _ _ H 52768 296 94 ltac:(vm_compute;auto)) as Y. rewrite Y0 in Y.
 pose proof (join_value d st 1 1 (node 52753) (node 56672) 0 0 ltac:(lia) ltac:(lia) V X) as Q.
 pose proof (join_value d st 1 2 (node 52768) _ 0 _ ltac:(lia) ltac:(lia) Y Q) as G.
 assert (F:PhysicalGuard.read d st 53196 false).
 { apply (Frame.compute _ _ H 53196 1 343 2
     (VExprUniOp VUniOr (join 3 2 (node 52768) (join 2 1 (node 52753) (node 56672)))) 0 ltac:(vm_compute;reflexivity)).
   unfold ev,node,join,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in V,X,Y.
   rewrite V,X,Y. reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ (gate_and _ _ H 57471 346 42 53196 57470 _ _
    ltac:(vm_compute;reflexivity) F (tap_bit _ _ H 57470 0 288 ltac:(vm_compute;auto)))) in W. discriminate.
Qed.
End Gates.
End NpcDeepPartGate.
