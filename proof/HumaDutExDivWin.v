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
From Huma Require Import HumaDutReadRoute HumaDutArbKill HumaDivControl.
From Huma Require Import HumaDutExDiv HumaDiv HumaDutArbBus.
From Huma Require Import HumaDutExDivSign.
Module ExDivWin.
Import ExDiv ExDivSign.
Record arb := Arb { other:link; inv:link; neg:link; any:link }.
Definition pending c a := join 2 1 (op (other a)) (op (done c)).
Definition priority c a :=
 atwidth (other a) 1 /\ atwidth (done c) 1 /\
 drives (inv a) 2 (VExprUniOp VUniNeg (RV.resize 2 (pending c a))) /\
 drives (neg a) 2 (VExprBinOp VBinAdd (op (inv a)) (RV.lit 2 1)) /\
 drives (winner c) 2 (VExprBinOp VBinBAnd (pending c a) (op (neg a))) /\
 drives (any a) 1 (VExprUniOp VUniOr (pending c a)).
Definition arb0 := Arb (L 52804 296 96) (L 53204 322 698) (L 53205 325 124) (L 53207 322 699).
Definition arb1 := Arb (L 52877 296 100) (L 53219 322 702) (L 53220 325 147) (L 53223 322 703).
Lemma checked0 : priority lane0 arb0.
Proof. vm_compute;repeat constructor. Qed.
Lemma checked1 : priority lane1 arb1.
Proof. vm_compute;repeat constructor. Qed.
Definition repeat193 e :=
 let a:=join 2 1 e e in let b:=join 4 2 a a in let f:=join 8 4 b b in
 let g:=join 16 8 f f in let h:=join 32 16 g g in let i:=join 64 32 h h in
 join 193 128 (join 65 64 e i) (join 128 64 i i).
Definition mask c n := repeat193 (tap_expr 1 (t (winner c) 2 n)).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Theorem selected c a : priority c a -> sel st (done c) = true ->
 word st (id (winner c)) = 1 /\ sel st (any a) = true.
Proof.
 intros (O & D & I & N & W & A) Done.
 pose proof (tap_bit _ _ H _ _ _ O) as x.
 pose proof (tap_bit _ _ H _ _ _ D) as y. unfold sel in Done. rewrite Done in y.
 set (b:=flag st (id (other a))) in *.
 pose proof (Pack.evaluate_join d st 1 (op (other a)) (op (done c))
   (Z.b2z b) (Z.b2z true) ltac:(lia) x y) as V.
 change (ev d st (pending c a) = value 2 (Pack.both 1 (Z.b2z b) (Z.b2z true))) in V.
 assert (P:rd d st (id (inv a)) = value 2 (if b then 0 else 2)).
 { apply (compute _ _ H _ _ _ _ _ _ I). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in V. rewrite V. destruct b;reflexivity. }
 assert (Q:rd d st (id (neg a)) = value 2 (if b then 1 else 3)).
 { apply (compute _ _ H _ _ _ _ _ _ N). unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr].
   unfold rd in P. rewrite P. destruct b;reflexivity. }
 assert (M:rd d st (id (winner c))=value 2 1).
 { apply (compute _ _ H _ _ _ _ _ _ W). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in V. rewrite V. change (ev d st (op (neg a))=value 2 (if b then 1 else 3)) in Q.
   unfold ev in Q. rewrite Q. destruct b;reflexivity. }
 split.
 - rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ W))) in M.
   unfold word. rewrite M;reflexivity.
 - apply (ReadRoute.bit_value d st). apply (compute _ _ H _ _ _ _ _ _ A).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in V. rewrite V.
   destruct b;reflexivity.
Qed.
Lemma repeat_value e b : ev d st e = value 1 (Z.b2z b) ->
 ev d st (repeat193 e) = value 193 (if b then 2^193-1 else 0).
Proof.
 intro T. pose proof (Pack.evaluate_join d st 1 _ _ _ _ ltac:(lia) T T) as A.
 pose proof (Pack.evaluate_join d st 2 _ _ _ _ ltac:(lia) A A) as B.
 pose proof (Pack.evaluate_join d st 4 _ _ _ _ ltac:(lia) B B) as C.
 pose proof (Pack.evaluate_join d st 8 _ _ _ _ ltac:(lia) C C) as D.
 pose proof (Pack.evaluate_join d st 16 _ _ _ _ ltac:(lia) D D) as E.
 pose proof (Pack.evaluate_join d st 32 _ _ _ _ ltac:(lia) E E) as F.
 pose proof (Pack.evaluate_join d st 64 _ _ _ _ ltac:(lia) F F) as G.
 pose proof (join_value d st 1 64 _ _ _ _ ltac:(lia) ltac:(lia) T F) as J.
 pose proof (join_value d st 65 128 _ _ _ _ ltac:(lia) ltac:(lia) J G) as R.
 destruct b;exact R.
Qed.
Lemma enabled_mask c a : priority c a -> sel st (done c) = true ->
 ev d st (mask c 0) = value 193 (2^193-1) /\ ev d st (mask c 1) = value 193 0.
Proof.
 intros P D. pose proof (proj1 (selected _ _ P D)) as X.
 destruct P as (_ & _ & _ & _ & W & _).
 pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ W))) as Y.
 rewrite X in Y. unfold rd in Y.
 split;[apply (repeat_value _ true)|apply (repeat_value _ false)];
   unfold tap_expr,t,node,ev;cbn [offset key evalExpr];rewrite Y;reflexivity.
Qed.
Lemma combine l m out a b c z :
 drives l 193 (VExprBinOp VBinBAnd a (mask c 0)) ->
 drives m 193 (VExprBinOp VBinBAnd b (mask c 1)) ->
 drives out 193 (VExprBinOp VBinBOr (op l) (op m)) ->
 ev d st (mask c 0) = value 193 (2^193-1) -> ev d st (mask c 1) = value 193 0 ->
 Select.good d st 193 a z -> (exists y, ev d st b=value 193 y) -> word st (id out) = z.
Proof.
 intros L M O A B [Z0 X] [y Y].
 assert (P:ev d st (op l)=value 193 z).
 { apply (compute _ _ H _ _ _ _ _ _ L). apply Pack.resize_same;[lia|exact Z0|].
   unfold ev. cbn [evalExpr]. fold (ev d st). rewrite A,X.
   change (Sret (HMapBits (szBAnd (Build_SZ z 193 false) (Build_SZ (2^193-1) 193 false))) = value 193 z).
   rewrite (Pack.mask 193 z ltac:(lia) Z0). reflexivity. }
 assert (Q:ev d st (op m)=value 193 0).
 { apply (compute _ _ H _ _ _ _ _ _ M). apply Pack.resize_same;[lia|lia|].
   unfold ev. cbn [evalExpr]. fold (ev d st). rewrite B,Y.
   change (value 193 (Z.land ((y mod 2^193) mod 2^193) 0) = value 193 0).
   rewrite Z.land_0_r;reflexivity. }
 assert (R:rd d st (id out)=value 193 z).
 { apply (compute _ _ H _ _ _ _ _ _ O). apply Pack.resize_same;[lia|exact Z0|].
   unfold ev. cbn [evalExpr]. fold (ev d st). rewrite P,Q.
   change (value 193 (Z.lor ((z mod 2^193) mod 2^193) 0) = value 193 z).
   rewrite Z.lor_0_r,!(Z.mod_small _ _ Z0);reflexivity. }
 rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ O))) in R.
 unfold word. rewrite R;reflexivity.
Qed.
End Circuit.
End ExDivWin.
