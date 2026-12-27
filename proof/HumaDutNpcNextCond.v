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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
From Huma Require Import HumaDutSeqTotal HumaDutUValue.
Import SeqCompare.
From Huma Require Import HumaDutStq HumaDutCsrIrq.
Module NpcNextCond.
(* A pair of BRUs in the RV32 configuration. The default of the RTL case is
   true for funct3=2 and 3 and the generated pmux has a separate X input
   for overlapping selectors. *)
Definition condition f x y :=
  if f =? 0 then x =? y else if f =? 1 then negb (x =? y) else
  if f =? 4 then signed x <? signed y else if f =? 5 then negb (signed x <? signed y) else
  if f =? 6 then x <? y else if f =? 7 then negb (x <? y) else true.
Definition selectors q :=
  join 6 4 (join 2 1 (node q) (node (q-1)))
    (join 4 2 (join 2 1 (node (q-2)) (node (q-3))) (join 2 1 (node (q-4)) (node (q-5)))).
Definition pickbit s n := VExprPriSelectConstRange s (RV.num n) (RV.num n).
Definition choose q unknown e ne l ge u gu :=
  let s := selectors q in
  VExprCond (VExprBinOp VBinBAnd s (VExprBinOp VBinSub s (RV.lit 6 1))) (node unknown)
    (VExprCond (pickbit s 5) (node e)
    (VExprCond (pickbit s 4) (node ne)
    (VExprCond (pickbit s 3) (node l)
    (VExprCond (pickbit s 2) (node ge)
    (VExprCond (pickbit s 1) (node u)
    (VExprCond (pickbit s 0) (node gu) (RV.lit 1 1))))))).
Section Run.
Variables d st : State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma iszero k p n a w x :
  row_at cells p n = Some (eqn k (VExprUniOp VUniNot (node a))) ->
  holds d st a w x -> B k (x =? 0).
Proof.
  intros T [X E]. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in E. rewrite E.
  change (value 1 (Z.land ((Z.b2z ((x mod 2^w) =? 0) mod 2) mod 2) 1) = value 1 (Z.b2z (x =? 0))).
  rewrite (Z.mod_small _ _ X). destruct (x =? 0); reflexivity.
Qed.
Lemma equal k p n a w x c :
  row_at cells p n = Some (eqn k (VExprBinOp VBinEq (node a) (RV.lit w c))) ->
  0<=c<2^w -> holds d st a w x -> B k (x =? c).
Proof.
  intros T C [X E]. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in E. rewrite E.
  change (value 1 (Z.land ((Z.b2z ((x mod 2^w) =? (c mod 2^w)) mod 2) mod 2) 1) = value 1 (Z.b2z (x =? c))).
  rewrite (Z.mod_small _ _ X), (Z.mod_small _ _ C). destruct (x =? c); reflexivity.
Qed.
Lemma compare a b x y e l u pe ne pl nl pu nu :
  row_at cells pe ne = Some (eqn e (VExprBinOp VBinEq (node a) (node b))) ->
  row_at cells pl nl = Some (eqn l (VExprBinOp VBinLt (Select.sign (node a)) (Select.sign (node b)))) ->
  row_at cells pu nu = Some (eqn u (VExprBinOp VBinLt (node a) (node b))) ->
  holds d st a 32 x -> holds d st b 32 y ->
  B e (x =? y) /\ B l (signed x <? signed y) /\ B u (x <? y).
Proof.
  intros E L U [X A] [Y D]. unfold rd in A,D. split; [|split].
  - apply (compute _ _ H _ _ _ _ _ _ E).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. rewrite A,D.
    change (value 1 (Z.land ((Z.b2z ((x mod 2^32) =? (y mod 2^32)) mod 2) mod 2) 1) = value 1 (Z.b2z (x =? y))).
    rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). destruct (x =? y);reflexivity.
  - apply (compute _ _ H _ _ _ _ _ _ L).
    unfold ev,node,Select.sign,RV.resize,RV.cast. cbn [evalExpr sfbits]. rewrite A,D.
    change (value 1 (Z.land ((Z.b2z (signed (x mod 2^32) <? signed (y mod 2^32)) mod 2) mod 2) 1) = value 1 (Z.b2z (signed x <? signed y))).
    rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). destruct (signed x <? signed y);reflexivity.
  - apply (compute _ _ H _ _ _ _ _ _ U).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. rewrite A,D.
    change (value 1 (Z.land ((Z.b2z ((x mod 2^32) <? (y mod 2^32)) mod 2) mod 2) 1) = value 1 (Z.b2z (x <? y))).
    rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). destruct (x <? y);reflexivity.
Qed.
Lemma run k p n q unknown e ne l ge u gu f x y v :
  row_at cells p n = Some (eqn k (choose q unknown e ne l ge u gu)) ->
  rd d st unknown = Sret v -> 0<=f<8 ->
  B q (f =? 0) -> B (q-1) (f =? 1) -> B (q-2) (f =? 4) ->
  B (q-3) (f =? 5) -> B (q-4) (f =? 6) -> B (q-5) (f =? 7) ->
  B e (x =? y) -> B ne (negb (x =? y)) ->
  B l (signed x <? signed y) -> B ge (negb (signed x <? signed y)) ->
  B u (x <? y) -> B gu (negb (x <? y)) -> B k (condition f x y).
Proof.
  intros T R D V0 V1 V4 V5 V6 V7 E N L G U M.
  apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,choose,pickbit,node,RV.resize,RV.cast. cbn [evalExpr].
  unfold PhysicalGuard.read in E,N,L,G,U,M. unfold rd in R.
  rewrite R,E,N,L,G,U,M.
  unfold selectors,join,RV.cast,node. cbn [evalExpr].
  unfold PhysicalGuard.read in V0,V1,V4,V5,V6,V7.
  rewrite !V0,!V1,!V4,!V5,!V6,!V7.
  assert (W:f=0 \/ f=1 \/ f=2 \/ f=3 \/ f=4 \/ f=5 \/ f=6 \/ f=7) by lia.
  unfold condition. destruct W as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];
    destruct (x =? y),(signed x <? signed y),(x <? y);reflexivity.
Qed.
End Run.
End NpcNextCond.
