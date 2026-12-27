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
Module PtwDrob.
Import Select ArbBus.
Definition pin k:=Tap k 130 None 846 (Z.to_nat (k-231966)).
Fixpoint tree (e:RV.expr) :=
  match e with
  | VExprId k => Wire 130 (pin k)
  | VExprBinOp VBinBOr (VExprBinOp VBinShl (VExprCast _ l) _) r => Cat (tree l) (tree r)
  | _ => Zero 0 end.
Definition array := Eval vm_compute in
  match row_at cells 225 6 with
  | Some (RV.Eqn _ _ _ _ (VExprBinOp VBinBAnd (VExprCast _ (VExprBinOp VBinShr e _)) _)) => tree e
  | _=>Zero 0 end.
Lemma registers : valid array.
Proof. apply PtwLineArray.sound. vm_compute;reflexivity. Qed.
Lemma total : width array=16640.
Proof. vm_compute;reflexivity. Qed.
Definition port k:RV.expr:=VExprBinOp VBinShr (expr array) (VExprBinOp VBinMul (low k 7) (RV.num 130)).
Definition item st q := Z.shiftr (val st array mod 2^16640) ((127-q)*130) mod 2^130.
Local Opaque array.
Record reader := Port { rid:tap; index8:link; allowed:link; shifted:link;
  inner:link; outer:link; fill1:link; fill2:link }.
Definition ports := [
  (Port (t (L 57950 217 42) 147 27) (L 199120 218 500) (L 199128 225 5) (L 199136 225 6) (L 199143 247 178) (L 199151 250 252) (L 364880 1 344) (L 364881 1 345));
  (Port (t (L 57966 217 43) 147 27) (L 199283 218 909) (L 199290 228 5) (L 199299 228 6) (L 199307 247 201) (L 199313 250 269) (L 364882 1 346) (L 364883 1 347));
  (Port (t (L 57983 217 44) 147 27) (L 199444 219 301) (L 199452 231 5) (L 199459 231 6) (L 199467 247 224) (L 199475 250 286) (L 364884 1 348) (L 364885 1 349));
  (Port (t (L 57999 217 45) 147 27) (L 199605 219 714) (L 199614 234 5) (L 199622 234 6) (L 199628 247 247) (L 199636 250 303) (L 364886 1 350) (L 364887 1 351));
  (Port (t (L 58015 217 46) 147 27) (L 199767 220 143) (L 199774 237 5) (L 199782 237 6) (L 199790 247 270) (L 199797 250 320) (L 364888 1 352) (L 364889 1 353));
  (Port (t (L 58031 217 47) 147 27) (L 199929 220 560) (L 199937 240 5) (L 199943 240 6) (L 199951 247 293) (L 199959 250 337) (L 364890 1 354) (L 364891 1 355));
  (Port (t (L 58047 217 48) 147 27) (L 200091 221 3) (L 200099 243 5) (L 200107 243 6) (L 200114 247 316) (L 200122 250 354) (L 364892 1 356) (L 364893 1 357));
  (Port (t (L 58063 217 49) 147 27) (L 200254 221 426) (L 200260 246 6) (L 200268 246 7) (L 200276 247 339) (L 200283 250 371) (L 364894 1 358) (L 364895 1 359))].
Definition channel i := nth i ports (hd (Port (Tap 0 0 None 0 0)
  (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)) ports).
Definition robno st i := bitSlice (word st (Dest.row i)) 27 34.
Definition inv c := VExprUniOp VUniNeg (RV.resize 8
  (join 8 7 (RV.lit 1 0) (tap_expr 7 (rid c)))).
Definition wired c :=
  proper 7 (rid c) /\
  drives (index8 c) 8 (inv c) /\
  drives (allowed c) 1 (PrfPort.legal_index (id (index8 c))) /\
  drives (shifted c) 130 (port (id (index8 c))) /\
  drives (inner c) 130 (VExprCond (op (allowed c)) (op (shifted c)) (op (fill1 c))) /\
  drives (outer c) 130 (VExprCond (PrfPort.high (id (index8 c))) (op (inner c)) (op (fill2 c))) /\
  PrfPort.filler (fill1 c) /\ PrfPort.filler (fill2 c).
Lemma ports_checked : Forall wired ports.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Lemma routed_port i : (i < 8)%nat -> wired (channel i).
Proof.
  intro I. apply (proj1 (Forall_forall _ _) ports_checked).
  apply nth_In. change (i<8)%nat. exact I.
Qed.
Definition report i:=nth i [199151;199313;199475;199636;199797;199959;200122;200283] 0.
Lemma match_port st i : (i < 8)%nat ->
  pick st 7 (rid (channel i)) = robno st i /\ word st (id (outer (channel i))) = word st (report i).
Proof. do 8 (destruct i; [intros;split;reflexivity|]);lia. Qed.
Section Frame.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation E := (ev d st).
Lemma array_shift k q :
  0 <= q < 128 -> E (low k 7) = value 7 (127-q) ->
  E (RV.resize 130 (port k)) = value 130 (item st q).
Proof.
  intros Q L. pose proof (proj2 (ArbBus.evaluate _ _ _ H registers)) as A. rewrite total in A.
  unfold ev,RV.resize,RV.cast,port in *. cbn [evalExpr sfbits]. rewrite A,L.
  change (Sret (HMapBits (szBAnd
    (Build_SZ (Z.shiftr (val st array mod 2^16640)
      ((((127-q) mod 2^7)*130) mod 2^32) mod 2^130) 130 false)
    (Build_SZ (2^130-1) 130 false))) = value 130 (item st q)).
  rewrite (Z.mod_small (127-q) (2^7) ltac:(lia)),(Z.mod_small ((127-q)*130) (2^32) ltac:(lia)).
  rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity.
Qed.
Lemma access c : wired c -> routed d st ->
  let a := pick st 7 (rid c) in
  0 <= a < 128 /\ word st (id (outer c)) = item st a.
Proof.
  intros (P & I & C & X & M & Y & T & F) U a.
  destruct (good_tap _ _ H 7 _ ltac:(lia) P) as [A D]. fold a in A,D.
  change (0 <= a < 128) in A. split; [exact A|].
  assert (J : ev d st (RV.resize 8 (inv c)) = value 8 (255-a)).
  { unfold ev,inv,join,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in D. rewrite D.
    assert (K : a = Z.of_nat (Z.to_nat a)) by lia.
    assert (N : (Z.to_nat a < 128)%nat) by lia.
    rewrite K. remember (Z.to_nat a) as i. do 128 (destruct i; [reflexivity|]). lia. }
  pose proof (compute _ _ H _ _ _ _ _ _ I J) as Ind.
  destruct (PrfPort.controls d st _ _ A Ind) as [Q [G L]].
  pose proof (compute _ _ H _ _ _ _ _ _ C L) as K.
  pose proof (array_shift _ _ A Q) as S.
  assert (V:0 <= item st a < 2^130) by (apply Z.mod_pos_bound;lia).
  pose proof (compute _ _ H _ _ _ _ _ _ X S) as Raw.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) V K Raw (U _ _ _ T)) as Mid.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ Y ltac:(lia) V G Mid (U _ _ _ F)) as Result.
  exact (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ Y) Result).
Qed.
End Frame.
Theorem on_trace start env snapshots j i : DutTrace.legal start env snapshots j ->
  (i<8)%nat -> let st := fst (snapshots j) in
  0 <= robno st i < 128 /\ word st (report i) = item st (robno st i).
Proof.
  intros L I st. destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]].
  destruct (match_port st i I) as [X Y]. rewrite <- X, <- Y.
  exact (access _ _ H _ (routed_port i I) U).
Qed.
End PtwDrob.
