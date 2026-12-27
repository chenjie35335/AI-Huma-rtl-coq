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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
Module PtwPacket.
Definition packed a x b y z :=
  (1 * 2^32 + a) * 2^97 + ((x * 2 + b)*2^64 + (y * 2^32 + z)).
Definition response st := word st 199987.
Definition first_addr st := if top st then event_addr st else saved_addr st.
Definition first_data st := if top st then raw st else saved_raw st.
Definition last_addr st := if top st then 0 else event_addr st.
Definition last_data st := if top st then 0 else raw st.
Definition root_packet :=
  join 130 97 (join 33 32 (RV.lit 1 1) (node 341012))
    (join 97 65 (node 280994) (RV.lit 65 0)).
Definition child_packet :=
  join 130 97 (join 33 32 (RV.lit 1 1) (node 232807))
    (join 97 64 (join 33 1 (node 232808) (RV.lit 1 1))
      (join 64 32 (node 341012) (node 280994))).

Lemma concat d st w n a b x y :
  0<w -> 0<n<2^32 -> good d st w a x -> good d st n b y ->
  good d st (w+n) (join (w+n) n a b) (x*2^n+y).
Proof.
  intros W N [X A] [Y B]. split.
  - rewrite Z.pow_add_r by lia. nia.
  - rewrite (join_value d st w n a b x y W N A B). unfold parts.
    rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y),or_to_plus.
    + rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
    + apply Z.bits_inj. intro i. rewrite Z.land_spec,Z.bits_0.
      destruct (Z_lt_ge_dec i n).
      * rewrite Z.shiftl_spec_low by lia. reflexivity.
      * assert (T:Z.testbit y i=false).
        { rewrite <-(Z.mod_small y _ Y). apply Z.mod_pow2_bits_high. lia. }
        rewrite T. apply andb_false_r.
Qed.

Lemma sample d st : observed d st ->
  response st = packed (first_addr st) (first_data st) (Z.b2z (negb (top st))) (last_addr st) (last_data st).
Proof.
  intro H. pose proof (PhysicalPc.get _ _ H 341012 32 810 71 ltac:(vm_compute;auto)) as A.
  pose proof (PhysicalPc.get _ _ H 280994 32 358 491 ltac:(vm_compute;auto)) as V.
  pose proof (PhysicalPc.get _ _ H 232807 32 846 841 ltac:(vm_compute;auto)) as P.
  pose proof (PhysicalPc.get _ _ H 232808 32 846 842 ltac:(vm_compute;auto)) as Q.
  assert (One:good d st 1 (RV.lit 1 1) 1) by (split;[lia|reflexivity]).
  assert (Zero:good d st 65 (RV.lit 65 0) 0) by (split;[lia|reflexivity]).
  pose proof (concat d st 1 32 _ (node 341012) _ _ ltac:(lia) ltac:(lia) One A) as Header.
  pose proof (concat d st 32 65 (node 280994) _ _ _ ltac:(lia) ltac:(lia) V Zero) as Body.
  pose proof (concat d st 33 97 _ _ _ _ ltac:(lia) ltac:(lia) Header Body) as Root.
  pose proof (concat d st 1 32 _ (node 232807) _ _ ltac:(lia) ltac:(lia) One P) as Header2.
  pose proof (concat d st 32 1 (node 232808) _ _ _ ltac:(lia) ltac:(lia) Q One) as Middle.
  pose proof (concat d st 32 32 (node 341012) (node 280994) _ _ ltac:(lia) ltac:(lia) A V) as End2.
  pose proof (concat d st 33 64 _ _ _ _ ltac:(lia) ltac:(lia) Middle End2) as Tail.
  pose proof (concat d st 33 97 _ _ _ _ ltac:(lia) ltac:(lia) Header2 Tail) as Child.
  destruct (LoadLogic.mux d st H 199987 811 428 130 177481 root_packet child_packet
    (top st) _ _ ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 177481 811 336 ltac:(vm_compute;auto)) Root Child) as [_ Y].
  unfold ev,node in Y. cbn [evalExpr] in Y. fold (rd d st) in Y.
  rewrite (proj1 (typed _ _ H 811 428 199987 130 ltac:(vm_compute;auto))) in Y.
  unfold response,word at 1. rewrite Y. cbn [value bits hbits zof].
  unfold packed,first_addr,first_data,last_addr,last_data,event_addr,saved_addr,saved_raw,raw.
  destruct (top st);[change (Z.b2z (negb true)) with 0;ring|reflexivity].
Qed.

Definition fields z a x b y t :=
  bitSlice z 129 130 = 1 /\ bitSlice z 97 129 = a /\ bitSlice z 65 97 = x /\
  bitSlice z 64 65 = b /\ bitSlice z 32 64 = y /\ bitSlice z 0 32 = t.

Lemma part z l h v hi lo :
  0<=l<=h -> 0<=v<2^(h-l) -> 0<=lo<2^l ->
  z=2^l*(2^(h-l)*hi+v)+lo -> bitSlice z l h=v.
Proof.
  intros A B C E. rewrite bitSlice_alt by lia. unfold bitSlice'.
  assert (D:2^(h-l)*hi+v=z/2^l) by (apply Z.div_unique with (r:=lo);[left|];assumption).
  rewrite <-D. symmetry. apply Z.mod_unique with (q:=hi); [left;assumption|reflexivity].
Qed.

Lemma unpack a x b y t : 0<=a<2^32 -> 0<=x<2^32 -> 0<=b<2 -> 0<=y<2^32 ->
  0<=t<2^32 -> fields (packed a x b y t) a x b y t.
Proof.
  intros A X B Y T. unfold fields,packed. repeat split.
  - apply part with (hi:=0) (lo:=a*2^97+x*2^65+b*2^64+y*2^32+t);lia.
  - apply part with (hi:=1) (lo:=x*2^65+b*2^64+y*2^32+t);lia.
  - apply part with (hi:=2^32+a) (lo:=b*2^64+y*2^32+t);lia.
  - apply part with (hi:=(2^32+a)*2^32+x) (lo:=y*2^32+t);lia.
  - apply part with (hi:=(2^32+a)*2^33+x*2+b) (lo:=t);lia.
  - apply part with (hi:=(2^32+a)*2^65+x*2^33+b*2^32+y) (lo:=0);lia.
Qed.

Theorem pins start env snaps k :
  DutTrace.legal start env snaps k ->
  let st := fst (snaps k) in
  fields (response st) (first_addr st) (first_data st) (Z.b2z (negb (top st)))
    (last_addr st) (last_data st).
Proof.
  intros L st. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
  rewrite (sample _ _ H).
  pose proof (proj1 (PhysicalPc.get _ _ H 341012 32 810 71 ltac:(vm_compute;auto))) as A.
  pose proof (proj1 (PhysicalPc.get _ _ H 280994 32 358 491 ltac:(vm_compute;auto))) as V.
  pose proof (proj1 (PhysicalPc.get _ _ H 232807 32 846 841 ltac:(vm_compute;auto))) as P.
  pose proof (proj1 (PhysicalPc.get _ _ H 232808 32 846 842 ltac:(vm_compute;auto))) as Q.
  unfold first_addr,first_data,last_addr,last_data,event_addr,saved_addr,saved_raw,raw.
  destruct (top st);apply unpack;try assumption;cbn;lia.
Qed.
End PtwPacket.
