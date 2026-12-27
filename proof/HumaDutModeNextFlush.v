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
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutPc HumaDutInput HumaDutSeqDecode.
From Huma Require Import HumaDutModeDut HumaDutModeTrace HumaDutModeRef HumaDutModeEvent
  HumaDutFetchLine HumaDutNpcFetch HumaDutPriority HumaDutLdStep.
Import ModeDut ModeEvent.
From Huma Require Import HumaDutModeStep.
From Huma Require Import HumaDutNpcRob.
Module ModeNextFlush.
Import RobFlags.
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma force k p n a e y :
  row_at cells p n = Some (eqn k (VExprBinOp VBinBOr (node a) e)) ->
  B a true -> ev d st e = value 1 (Z.b2z y) -> B k true.
Proof.
  intros R X Y. apply (compute _ _ H _ _ _ _ _ _ R).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. fold (ev d st). rewrite Y.
  unfold ev,node. cbn [evalExpr]. unfold PhysicalGuard.read in X. rewrite X. destruct y;reflexivity.
Qed.
Lemma extend k p n a b q r :
  row_at cells p n = Some (eqn k (VExprBinOp VBinBOr (node a) (node b))) ->
  located q r b 1 -> B a true -> B k true.
Proof. intros T L X. exact (force _ _ _ _ _ _ T X (tap_bit _ _ H _ _ _ L)). Qed.
Lemma begins k l p n q r a u v b c i j :
  row_at cells p n = Some (eqn k (VExprBinOp VBinBOr (node a) (node b))) ->
  row_at cells q r = Some (eqn l (VExprBinOp VBinBOr (node k) (node c))) ->
  located u v a 1 ->
  row_at cells 218 i = Some (eqn b (test (tap_expr 5 (row 0 0)) (RV.lit 5 14))) ->
  row_at cells 218 j = Some (eqn c (test (tap_expr 5 (row 0 0)) (RV.lit 5 15))) ->
  kind st 0 = 14 \/ kind st 0 = 15 -> B l true.
Proof.
  intros T U A M S R.
  pose proof (gate_or d st H _ _ _ _ _ _ _ T (tap_bit _ _ H _ _ _ A)
    (TrapPriority.kind_eq _ _ H _ _ _ M ltac:(lia))) as X.
  pose proof (gate_or d st H _ _ _ _ _ _ _ U X
    (TrapPriority.kind_eq _ _ H _ _ _ S ltac:(lia))) as Y.
  destruct R as [R|R];rewrite R in Y; destruct (flag st a);exact Y.
Qed.
Lemma requests :
  kind st 0 = 14 \/ kind st 0 = 15 ->
  B 58446 true /\ B 89878 true.
Proof.
  intro R.
  pose proof (begins 58195 58197 247 150 250 228 58193 222 260 58194 58196 276 277
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) R) as X58197.
  pose proof (begins 89870 89871 247 157 250 236 89869 222 267 89880 89881 290 291
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) R) as X89871.
  pose proof (RobFlags.field_at d st H 0 5 ltac:(lia) ltac:(lia)) as Q.
  pose proof (extend 58198 251 76 58197 58213 218 283 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X58197) as X58198.
  pose proof (extend 58199 266 39 58198 58211 218 282 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X58198) as X58199.
  pose proof (extend 58201 267 623 58199 58200 218 278 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X58199) as X58201.
  pose proof (extend 58208 268 54 58201 58206 250 227 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X58201) as X58208.
  pose proof (force 58209 268 458 58208 (field 0 5) _ ltac:(vm_compute;reflexivity) X58208 Q) as X58209.
  pose proof (extend 58445 269 580 58209 58214 247 151 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X58209) as X58445.
  pose proof (extend 58446 270 420 58445 58215 218 284 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X58445) as X58446.
  pose proof (extend 89872 251 84 89871 89883 218 293 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X89871) as X89872.
  pose proof (extend 89873 266 47 89872 89884 218 294 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X89872) as X89873.
  pose proof (extend 89874 267 630 89873 89877 218 289 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X89873) as X89874.
  pose proof (extend 89875 268 60 89874 89894 250 235 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X89874) as X89875.
  pose proof (force 89876 268 463 89875 (field 0 5) _ ltac:(vm_compute;reflexivity) X89875 Q) as X89876.
  split;[exact X58446|].
  exact (CsrIrq.lor d st H 89878 269 585 89876 58447 _ _ ltac:(vm_compute;reflexivity)
    X89876 (proj1 (CsrIrq.actual _ _ H))).
Qed.
Definition parallel := Select.tree 1 (node 58581) (node 58580) (node 58579) (node 58578)
  (node 58577) (node 58576) (node 58575) (node 58468).
Lemma blocked : B 58446 true -> rd d st 58582 = value 8 0.
Proof.
  intro X.
  assert (Y : B 58460 false).
  { apply (compute _ _ H 58460 1 277 92 (VExprUniOp VUniNot (node 58446)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in X. now rewrite X. }
  pose proof (CsrIrq.land d st H 58461 278 656 58459 58460 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 58459 121 366 ltac:(vm_compute;auto)) Y) as Z0. rewrite andb_false_r in Z0.
  pose proof (Select.packed8 d st 1 (node 58581) (node 58580) (node 58579) (node 58578) (node 58577) (node 58576) (node 58575) (node 58468) _ _ _ _ _ _ _ _ ltac:(lia)
    (PhysicalPc.get d st H 58581 1 288 227 ltac:(vm_compute;auto))
    (PhysicalPc.get d st H 58580 1 288 225 ltac:(vm_compute;auto))
    (PhysicalPc.get d st H 58579 1 288 223 ltac:(vm_compute;auto))
    (PhysicalPc.get d st H 58578 1 288 221 ltac:(vm_compute;auto))
    (PhysicalPc.get d st H 58577 1 288 219 ltac:(vm_compute;auto))
    (PhysicalPc.get d st H 58576 1 288 217 ltac:(vm_compute;auto))
    (PhysicalPc.get d st H 58575 1 288 215 ltac:(vm_compute;auto))
    (PhysicalPc.get d st H 58468 1 278 657 ltac:(vm_compute;auto))
    ) as [_ [_ [v [V _]]]].
  apply (compute _ _ H 58582 8 295 230 (VExprCond (node 58461) parallel (RV.lit 8 0))
    0 ltac:(vm_compute;reflexivity)).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). unfold parallel. rewrite V.
  unfold ev,node. cbn [evalExpr]. unfold PhysicalGuard.read in Z0. now rewrite Z0.
Qed.
Lemma flush i : EdgeRetire.rob_valid st i = 1 ->
  kind st 0 = 14 \/ kind st 0 = 15 -> flag st 89879 = true.
Proof.
  intros A R. destruct (requests R) as [X Y].
  pose proof (tap_bit _ _ H 58454 286 41 ltac:(vm_compute;auto)) as E.
  pose proof (CsrIrq.land d st H 89879 287 110 58454 89878 _ _ ltac:(vm_compute;reflexivity) E Y) as Z0.
  rewrite (ReadRoute.bit_value _ _ _ _ Z0). destruct (flag st 58454);[reflexivity|].
  pose proof (blocked X) as V.
  assert (D : rd d st 58583 = value 8 0).
  { apply (compute _ _ H 58583 8 296 549 (VExprCond (node 58454) (RV.lit 8 1) (node 58582)) _
      ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in V. unfold PhysicalGuard.read in E.
    now rewrite E,V. }
  rewrite (proj2 (PhysicalPc.get _ _ H 58583 8 296 549 ltac:(vm_compute;auto))) in D. injection D as D.
  unfold EdgeRetire.rob_valid,bitSlice in A. rewrite D,Z.shiftr_0_l,Z.land_0_l in A. discriminate.
Qed.
End Circuit.
End ModeNextFlush.
