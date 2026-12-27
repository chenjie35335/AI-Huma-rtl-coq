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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRobMask HumaDutWbRobRest HumaDutWbRobStep HumaDutWbRobKeep HumaDutWbRobEdge.
From Huma Require Import HumaDutWbRobLanes.
Module WbRobLoadFire.
Import WbRobMask WbRobRest WbRobLanes.
Definition claims st n := exists l, In l lanes /\
  flag st (id (pulse l)) = true /\ word st (id (address l)) = Z.of_nat n.
Definition wired l := atwidth (address l) 7 /\ atwidth (pulse l) 1.
Lemma valid u : In (select_load u) lanes /\ wired (select_load u).
Proof.
  unfold select_load. repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    (split;[vm_compute;auto 6|vm_compute;repeat constructor;discriminate]).
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma high k :
  existsb (Z.eqb k) high_masks = true -> Z.testbit (word st k) 0 = true.
Proof.
  intro E. apply existsb_exists in E. destruct E as [x [I X]]. apply Z.eqb_eq in X. subst k.
  assert (F:exists p g, (g=2 \/ g=4) /\ row_at cells 0 p =
    Some (assignment x 3 (VExprUniOp VUniNeg (RV.resize 3 (RV.lit 3 g))))).
  { destruct I as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]].
    - exists 340%nat,2. split;[auto|vm_compute;reflexivity].
    - exists 341%nat,2. split;[auto|vm_compute;reflexivity].
    - exists 342%nat,2. split;[auto|vm_compute;reflexivity].
    - exists 343%nat,4. split;[auto|vm_compute;reflexivity].
    - exists 344%nat,4. split;[auto|vm_compute;reflexivity].
    - exists 345%nat,4. split;[auto|vm_compute;reflexivity].
    - exists 346%nat,2. split;[auto|vm_compute;reflexivity].
    - exists 347%nat,2. split;[auto|vm_compute;reflexivity]. }
  destruct F as (p & g & D & M).
  assert (B:rd d st x = value 3 (7-g)).
  { apply (compute _ _ H _ _ _ _ _ _ M). destruct D as [->| ->];reflexivity. }
  rewrite (proj1 (typed d st H 0 p x 3 (width_of (L x 0 p) 3 _ M))) in B.
  unfold word. rewrite B. destruct D as [->| ->];reflexivity.
Qed.
Lemma compare n l c :
  drives c 1 (expr n l) -> atwidth (address l) 7 -> (n<128)%nat ->
  PhysicalGuard.read d st (id c) (word st (id (address l)) =? Z.of_nat n).
Proof.
  intros D T I. destruct (PhysicalPc.get _ _ H _ _ _ _ T) as [B E].
  apply (compute _ _ H _ _ _ _ _ _ D).
  unfold expr. destruct (Nat.eqb n 0) eqn:N.
  - apply Nat.eqb_eq in N. subst n. unfold ev,RV.resize,RV.cast,op,node.
    cbn [evalExpr sfbits]. unfold rd in E. rewrite E.
    set (q:=word st (id (address l))).
    change (value 1 (Z.land ((Z.b2z ((q mod 2^7) =? 0) mod 2) mod 2) 1) = value 1 (Z.b2z (q =? 0))).
    fold q in B. rewrite (Z.mod_small _ _ B). destruct (q =? 0);reflexivity.
  - unfold test,ev,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits]. unfold rd in E. rewrite E.
    set (q:=word st (id (address l))). set (z:=Z.of_nat n).
    change (value 1 (Z.land ((Z.b2z ((q mod 2^7) =? (z mod 2^7)) mod 2) mod 2) 1) = value 1 (Z.b2z (q =? z))).
    fold q in B. rewrite (Z.mod_small _ _ B), (Z.mod_small z (2^7) ltac:(unfold z;lia)).
    destruct (q =? z);reflexivity.
Qed.
Lemma fired n u :
  checked (row_at cells) n u -> (n<128)%nat ->
  flag st (id (change_en u)) = true -> Z.testbit (word st (id (filter_bits u))) 0 = false ->
  claims st n.
Proof.
  unfold checked. destruct (id (filter_bits u) <? 89756);intros C N F M.
  - destruct C as [A B]. destruct (valid u) as [I [T U]].
    rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ B
      (tap_bit d st H _ _ _ U) (compare _ _ _ A T N))) in F.
    rewrite andb_true_iff,Z.eqb_eq in F. exists (select_load u). auto.
  - rewrite (high _ C) in M. discriminate.
Qed.
End Circuit.
End WbRobLoadFire.
