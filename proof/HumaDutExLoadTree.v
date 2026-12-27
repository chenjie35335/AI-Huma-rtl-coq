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
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutExLoadWidth HumaDutExLoadRob HumaDutStqWrite.
Module ExLoadTree.
Record payload := Payload { meta : ExLoadWidth.report; seen : link; raw : link }.
Inductive atom := Seen | Wrap | VA | PA | Data | Size | Pad.
Definition bits a := match a with Seen | Wrap => 1 | Size | Pad => 3 | _ => 32 end.
Definition src p a := match a with
  | Seen => Some (direct (seen p) 1)
  | Wrap => Some (ExLoadWidth.field (ExLoadWidth.entry (meta p)) 177)
  | VA => Some (ExLoadWidth.field (ExLoadWidth.entry (meta p)) 103)
  | PA => Some (ExLoadWidth.field (ExLoadWidth.entry (meta p)) 70)
  | Data => Some (direct (raw p) 32)
  | Size => Some (t (ExLoadWidth.bytes (meta p)) 4 0)
  | Pad => None end.
Definition valid p := forall a, match src p a with
  | Some x => proper (bits a) x | None => True end.
Inductive tree := Leaf (a:atom) | Cat (l r:tree).
Fixpoint build p u :=
  match u with
  | Leaf a => match src p a with
    | Some x => ArbBus.Wire (bits a) x | None => ArbBus.Zero (bits a) end
  | Cat l r => ArbBus.Cat (build p l) (build p r) end.
Fixpoint width u := match u with
  | Leaf a => bits a | Cat l r => width l + width r end.
Fixpoint find u o n :=
  match u with
  | Leaf a => if (o =? 0) && (n =? bits a) then Some a else None
  | Cat l r => if o+n <=? width r then find r o n
    else if width r <=? o then find l (o-width r) n else None end.
Lemma length p u : ArbBus.width (build p u) = width u.
Proof. induction u as [a|l X r Y]; [destruct a;reflexivity|cbn [build width ArbBus.width];now rewrite X,Y]. Qed.
Lemma positive u : 0 < width u.
Proof. induction u as [a|l X r Y];[destruct a;reflexivity|cbn [width];lia]. Qed.
Lemma checked p u : valid p -> width u < 2^32 -> ArbBus.valid (build p u).
Proof.
  intro P. induction u as [a|l X r Y].
  - intro W. specialize (P a). cbn [build]. destruct (src p a);cbn [ArbBus.valid];
      try split;try assumption;destruct a;reflexivity.
  - cbn [width build ArbBus.valid]. rewrite !length. pose proof (positive l). pose proof (positive r).
    intro W. split;[apply X;lia|]. split;[apply Y;lia|lia].
Qed.
Lemma project p u o n a : find u o n = Some a ->
  ArbBus.field (build p u) o n = Some (src p a).
Proof.
  revert o. induction u as [b|l X r Y];intro o;cbn [build find].
  - destruct ((o =? 0) && (n =? bits b)) eqn:F;[|discriminate]. intro K. injection K as <-.
    destruct (src p b);cbn [ArbBus.field]; [now rewrite F|].
    apply andb_true_iff in F as [A B]. apply Z.eqb_eq in A,B. rewrite A,B,Z.add_0_l,Z.leb_refl. reflexivity.
  - cbn [ArbBus.field]. rewrite length. destruct (o+n <=? width r); [apply Y|].
    destruct (width r <=? o);[apply X|discriminate].
Qed.
(* Structural sharing of the 128 repetitions after synthesis has
   rebalanced their concatenation, including across slot boundaries. *)
Definition shape :=
  let c0 := Cat (Leaf Seen) (Leaf Wrap) in
  let c1 := Cat (Leaf VA) (Leaf PA) in
  let c2 := Cat c0 c1 in
  let c3 := Cat (Leaf Data) (Leaf Size) in
  let c4 := Cat (Leaf Pad) (Leaf Seen) in
  let c5 := Cat c3 c4 in
  let c6 := Cat c2 c5 in
  let c7 := Cat (Leaf Wrap) (Leaf VA) in
  let c8 := Cat (Leaf PA) (Leaf Data) in
  let c9 := Cat c7 c8 in
  let c10 := Cat (Leaf Size) (Leaf Pad) in
  let c11 := Cat c10 c0 in
  let c12 := Cat c9 c11 in
  let c13 := Cat c6 c12 in
  let c14 := Cat c1 c3 in
  let c15 := Cat c4 c7 in
  let c16 := Cat c14 c15 in
  let c17 := Cat c8 c10 in
  let c18 := Cat c17 c2 in
  let c19 := Cat c16 c18 in
  let c20 := Cat c13 c19 in
  let c21 := Cat c5 c9 in
  let c22 := Cat c11 c14 in
  let c23 := Cat c21 c22 in
  let c24 := Cat c15 c17 in
  let c25 := Cat c24 c6 in
  let c26 := Cat c23 c25 in
  let c27 := Cat c20 c26 in
  let c28 := Cat c12 c16 in
  let c29 := Cat c18 c21 in
  let c30 := Cat c28 c29 in
  let c31 := Cat c22 c24 in
  let c32 := Cat c31 c13 in
  let c33 := Cat c30 c32 in
  let c34 := Cat c27 c33 in
  let c35 := Cat c19 c23 in
  let c36 := Cat c25 c28 in
  let c37 := Cat c35 c36 in
  let c38 := Cat c29 c31 in
  let c39 := Cat c38 c20 in
  let c40 := Cat c37 c39 in
  let c41 := Cat c26 c30 in
  let c42 := Cat c32 c35 in
  let c43 := Cat c41 c42 in
  let c44 := Cat c40 c43 in
  let c45 := Cat c34 c44 in
  let c46 := Cat c36 c38 in
  let c47 := Cat c46 c27 in
  let c48 := Cat c33 c37 in
  let c49 := Cat c47 c48 in
  let c50 := Cat c39 c41 in
  let c51 := Cat c42 c46 in
  let c52 := Cat c50 c51 in
  let c53 := Cat c49 c52 in
  let c54 := Cat c45 c53 in
  c54. 
Definition vector p := build p shape.
Lemma size : width shape = 13312.
Proof. vm_compute;reflexivity. Qed.
Definition layout q :=
  let j := ExLoadRob.start q in
  find shape j 3 = Some Pad /\ find shape (j+3) 3 = Some Size /\
  find shape (j+6) 32 = Some Data /\ find shape (j+38) 32 = Some PA.
Lemma all : fold_right (fun n P => layout (Z.of_nat n) /\ P) True (seq 0 128).
Proof. vm_compute;do 128 (split;[repeat split|]);exact I. Qed.
Lemma fields q : 0<=q<128 -> layout q.
Proof.
  intro Q. assert (N : In (Z.to_nat q) (seq 0 128)) by (apply in_seq;lia).
  pose proof all as C. revert N C. generalize (seq 0 128).
  induction l as [|n ns IH];[contradiction|]. intros [E|N] [P R].
  - rewrite E,Z2Nat.id in P by lia. exact P.
  - now apply IH.
Qed.
Local Opaque shape.
Lemma ready p : valid p -> ArbBus.valid (vector p).
Proof. intro V. apply checked;[exact V|rewrite size;lia]. Qed.
Lemma total p : ArbBus.width (vector p) = 13312.
Proof. unfold vector. now rewrite length,size. Qed.
End ExLoadTree.
