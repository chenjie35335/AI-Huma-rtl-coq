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
From Huma Require Import HumaDutStqPack HumaDutExLoadRob HumaDutLdTrace.
From Huma Require Import HumaDutPtwNextLineArray HumaDutWalkNext HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck HumaDutPtwNextDrobStep HumaDutMatchDiagTrace
  HumaDutStqWrite HumaDutRobFlags.
Module PtwDPaths.
Import ArbBus PtwDrobCheck Select.
Definition pin (t:tap):=L (key t) (Bus.page t) (Bus.index t).
Definition tapb f t w := widthb f (pin t) (size t) &&
 match offset t with None=>size t=?w | Some i=>(0<=?i) && (i+w<=?size t) && (size t<?2^32) end.
Lemma tap_ok t w : tapb cell t w=true -> proper w t.
Proof.
 unfold tapb. rewrite andb_true_iff. intros [T S]. split;[exact (size_ok _ _ T)|].
 destruct (offset t);[now rewrite !andb_true_iff,!Z.leb_le,Z.ltb_lt in S;tauto|now apply Z.eqb_eq].
Qed.
Fixpoint validb f b := match b with
 | Zero n=>0<?n | Wire n t=>(0<?n) && tapb f t n
 | Cat a c=>validb f a && validb f c && (0<?width a) && (0<?width c) && (width c<?2^32) end.
Lemma valid_ok b : validb cell b=true -> valid b.
Proof.
 induction b as [n|n t|a A c C];cbn [validb valid];rewrite ?andb_true_iff,?Z.ltb_lt.
 - auto.
 - intros [N T]. split;[assumption|now apply tap_ok].
 - tauto.
Qed.
Definition point:=(Z*Z)%type.
Definition sense st (x:point):=Z.testbit (word st (fst x)) (snd x).
Definition place t i:point:=(key t,match offset t with Some o=>i+o|None=>i end).
Fixpoint origin b i:option point:=match b with
 | Zero _=>None
 | Wire _ t=>Some (place t i)
 | Cat a c=>if i<?width c then origin c i else origin a (i-width c) end.
Definition readout st x := match x with Some p=>sense st p|None=>false end.
Lemma tapped st t n i : proper n t -> 0<=i<n ->
 Z.testbit (pick st n t) i=sense st (place t i).
Proof.
 intros [_ P] I. unfold pick,place,sense. destruct (offset t) as [o|];[|reflexivity].
 rewrite MatchDiagTrace.slice_bits by lia.
 replace ((i<?0) || (n<=?i)) with false by (symmetry;rewrite orb_false_iff,Z.ltb_ge,Z.leb_gt;lia).
 reflexivity.
Qed.
Lemma at_bit st b i : valid b -> 0<=i<width b ->
 Z.testbit (val st b) i = readout st (origin b i).
Proof.
 revert i. induction b as [n|n t|a A c C];cbn [valid val width origin];intros i V I.
 - apply Z.testbit_0_l.
 - exact (tapped _ _ _ _ (proj2 V) I).
 - destruct V as [X [Y [N [M K]]]].
   assert (E : forall x o, 0<=o -> Z.testbit (StqWrite.cut x o 1) 0=Z.testbit x o).
   { intros x o O. unfold StqWrite.cut. rewrite MatchDiagTrace.slice_bits by lia. reflexivity. }
   rewrite <- E by lia. rewrite StqWrite.cut_split by lia.
   destruct (i<?width c) eqn:G.
   + apply Z.ltb_lt in G. rewrite E by lia. apply C;[assumption|lia].
   + apply Z.ltb_ge in G. rewrite E by lia. apply A;[assumption|lia].
Qed.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Lemma ctrl t : proper 1 t ->
 ev d st (tap_expr 1 t)=value 1 (Z.b2z (sense st (place t 0))).
Proof.
 intro P. rewrite (RobFlags.bit_at _ _ H _ P), <- (tapped _ _ _ 0 P ltac:(lia)).
 pose proof (proj1 (good_tap _ _ H 1 _ ltac:(lia) P)) as W.
 change (0<=pick st 1 t<2) in W.
 assert (pick st 1 t=0 \/ pick st 1 t=1) as [-> | ->] by lia;reflexivity.
Qed.
End Logic.
End PtwDPaths.
