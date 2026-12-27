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
Module ExLoadRetire.
Import Select StqPack ExLoadRob.
Local Opaque array.
Record reader := Port { rid:tap; index8:link; allowed:link; shifted:link;
  inner:link; outer:link; fill1:link; fill2:link }.
Definition ports := [
  (Port (t (L 57950 217 42) 147 27) (L 177050 218 386) (L 177051 224 10) (L 177052 224 11) (L 177053 247 174) (L 177054 250 248) (L 364154 0 1832) (L 364155 0 1833));
  (Port (t (L 57966 217 43) 147 27) (L 177061 218 787) (L 177062 227 10) (L 177064 227 11) (L 177065 247 197) (L 177066 250 265) (L 364156 0 1834) (L 364157 0 1835));
  (Port (t (L 57983 217 44) 147 27) (L 177073 219 171) (L 177074 230 10) (L 177075 230 11) (L 177076 247 220) (L 177078 250 282) (L 364158 0 1836) (L 364159 0 1837));
  (Port (t (L 57999 217 45) 147 27) (L 177084 219 576) (L 177085 233 10) (L 177086 233 11) (L 177087 247 243) (L 177088 250 299) (L 364160 0 1838) (L 364161 0 1839));
  (Port (t (L 58015 217 46) 147 27) (L 177096 219 983) (L 177097 236 10) (L 177098 236 11) (L 177099 247 266) (L 177100 250 316) (L 364162 0 1840) (L 364163 0 1841));
  (Port (t (L 58031 217 47) 147 27) (L 177107 220 406) (L 177108 239 10) (L 177109 239 11) (L 177110 247 289) (L 177111 250 333) (L 364164 0 1842) (L 364165 0 1843));
  (Port (t (L 58047 217 48) 147 27) (L 177117 220 817) (L 177118 242 10) (L 177120 242 11) (L 177121 247 312) (L 177122 250 350) (L 364166 0 1844) (L 364167 0 1845));
  (Port (t (L 58063 217 49) 147 27) (L 177129 221 254) (L 177130 245 10) (L 177131 245 11) (L 177132 247 335) (L 177134 250 367) (L 364168 0 1846) (L 364169 0 1847))].
Definition channel i := nth i ports (hd (Port (Tap 0 0 None 0 0)
  (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)) ports).
Definition robno st i := bitSlice (word st (Dest.row i)) 27 34.
Definition inv c := VExprUniOp VUniNeg (RV.resize 8
  (join 8 7 (RV.lit 1 0) (tap_expr 7 (rid c)))).
Definition wired c :=
  proper 7 (rid c) /\
  drives (index8 c) 8 (inv c) /\
  drives (allowed c) 1 (PrfPort.legal_index (id (index8 c))) /\
  drives (shifted c) 104 (ExLoadRob.port (id (index8 c))) /\
  drives (inner c) 104 (VExprCond (op (allowed c)) (op (shifted c)) (op (fill1 c))) /\
  drives (outer c) 104 (VExprCond (PrfPort.high (id (index8 c))) (op (inner c)) (op (fill2 c))) /\
  PrfPort.filler (fill1 c) /\ PrfPort.filler (fill2 c).
Lemma ports_checked : Forall wired ports.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Lemma routed_port i : (i < 8)%nat -> wired (channel i).
Proof.
  intro I. apply (proj1 (Forall_forall _ _) ports_checked).
  apply nth_In. change (i<8)%nat. exact I.
Qed.
Lemma match_port st i : (i < 8)%nat ->
  pick st 7 (rid (channel i)) = robno st i /\ word st (id (outer (channel i))) = LdTrace.report st i.
Proof. do 8 (destruct i; [intros;split;reflexivity|]);lia. Qed.
Section Frame.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation E := (ev d st).
Lemma array_shift k q :
  0 <= q < 128 -> E (low k 7) = value 7 (127-q) ->
  E (RV.resize 104 (ExLoadRob.port k)) = value 104 (item st q).
Proof.
  intros Q L. pose proof (evaluate _ _ _ H registers) as A. rewrite total in A.
  unfold ev,RV.resize,RV.cast,ExLoadRob.port in *. cbn [evalExpr sfbits]. rewrite A,L.
  change (Sret (HMapBits (szBAnd
    (Build_SZ (Z.shiftr (pack st array mod 2^13312)
      ((((127-q) mod 2^7)*104) mod 2^32) mod 2^104) 104 false)
    (Build_SZ (2^104-1) 104 false))) = value 104 (item st q)).
  rewrite (Z.mod_small (127-q) (2^7) ltac:(lia)),(Z.mod_small ((127-q)*104) (2^32) ltac:(lia)).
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
  assert (V:0 <= item st a < 2^104) by (apply Z.mod_pos_bound;lia).
  pose proof (compute _ _ H _ _ _ _ _ _ X S) as Raw.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) V K Raw (U _ _ _ T)) as Mid.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ Y ltac:(lia) V G Mid (U _ _ _ F)) as Result.
  exact (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ Y) Result).
Qed.
End Frame.
Theorem on_trace start env snapshots j i : DutTrace.legal start env snapshots j ->
  (i<8)%nat -> let st := fst (snapshots j) in
  0 <= robno st i < 128 /\ LdTrace.report st i = item st (robno st i).
Proof.
  intros L I st. destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]].
  destruct (match_port st i I) as [X Y]. rewrite <- X, <- Y.
  exact (access _ _ H _ (routed_port i I) U).
Qed.
End ExLoadRetire.
