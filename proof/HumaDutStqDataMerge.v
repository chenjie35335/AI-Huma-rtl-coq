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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataPrf HumaDutStqDataSelect HumaDutReadZero
  HumaDutArb HumaDutArbGate HumaDutArbMerge HumaDutArbMarks HumaDutArbEnable.
Import ReadZero Arb StqDataSelect.
From Huma Require Import HumaDutStqDataPath HumaDutReadRoute.
Import StqDataPath ArbMarks.
Module StqDataMerge.
Definition read st n o := match o with Some t => pick st n t | None => 0 end.
Definition hit st k c := (read st 1 (v c) =? 1) && (pick st 7 (a c) =? k).
Definition term st k c := if hit st k c then read st 32 (x c) else 0.
Definition merged st k cs := fold_right Z.lor 0 (map (term st k) cs).
Lemma empty st k cs : existsb (hit st k) cs = false -> merged st k cs = 0.
Proof.
  unfold merged. induction cs as [|c cs IH];[reflexivity|].
  cbn [existsb map fold_right]. rewrite orb_false_iff. intros [A B]. unfold term at 1.
  now rewrite A, (IH B).
Qed.
Section Run.
Variables d st:State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation G := (good d st).
Lemma optional_good w t : 0 < w -> ok w t -> G w (optional w t) (read st w t).
Proof.
  destruct t as [t|];intros W P;[exact (good_tap _ _ H _ _ W P)|].
  cbn [read]. split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity].
Qed.
Lemma comparison s c p :
  proper 7 (StqDataPrf.source (rf s)) -> legal c -> test s c p ->
  B (id (gate p)) (hit st (StqDataPrf.tagno st (rf s)) c).
Proof.
  intros T (V & A & X) (C & Y & _).
  destruct (good_tap _ _ H 7 _ ltac:(lia) T) as [N E].
  destruct (good_tap _ _ H 7 _ ltac:(lia) A) as [J F].
  assert (D : B (id (cmp p)) (pick st 7 (a c) =? StqDataPrf.tagno st (rf s))).
  { apply (compute _ _ H _ _ _ _ _ _ C).
    unfold ev,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite E,F.
    unfold StqDataPrf.tagno.
    set (u:=pick st 7 (a c)) in *. set (w:=pick st 7 (StqDataPrf.source (rf s))) in *.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (u mod 2^7 =? w mod 2^7)))) =
      value 1 (Z.b2z (u =? w))).
    rewrite (Z.mod_small _ _ J),(Z.mod_small _ _ N). destruct (u =? w);reflexivity. }
  apply (ReadZero.logical _ _ H _ _ _ _ _ Y);[|exact D].
  destruct (optional_good 1 _ ltac:(lia) V) as [Z U]. rewrite U.
  change (0 <= read st 1 (v c) < 2) in Z.
  assert (read st 1 (v c) = 0 \/ read st 1 (v c) = 1) as [-> | ->] by lia;reflexivity.
Qed.
Lemma mask_value s c p :
  proper 7 (StqDataPrf.source (rf s)) -> legal c -> test s c p ->
  G 32 (op (masked p)) (term st (StqDataPrf.tagno st (rf s)) c).
Proof.
  intros T C S. pose proof (comparison _ _ _ T C S) as G0.
  pose proof (ArbGate.expand d st (op (gate p)) _ G0) as M.
  destruct (optional_good 32 _ ltac:(lia) (proj2 (proj2 C))) as [V D].
  destruct S as [_ [_ E]]. unfold term. set (y:=read st 32 (x c)) in *.
  set (b:=hit st (StqDataPrf.tagno st (rf s)) c) in *.
  assert (R:0<=(if b then y else 0)<2^32) by (destruct b;lia).
  split;[exact R|]. apply (compute _ _ H _ _ _ _ _ _ E).
  apply Pack.resize_same;[lia|exact R|]. unfold ev. cbn [evalExpr]. fold (ev d st). rewrite D,M.
  change (Sret (HMapBits (szBAnd (Build_SZ y 32 false)
    (Build_SZ (if b then 2^32-1 else 0) 32 false))) = value 32 (if b then y else 0)).
  destruct b.
  - rewrite (Pack.mask 32 y ltac:(lia) V). reflexivity.
  - unfold szBAnd,szNorm,szNormZ. cbn [zof szof snof]. rewrite !Z.mod_0_l,Z.land_0_r by lia. reflexivity.
Qed.
Lemma sum s cs ps :
  proper 7 (StqDataPrf.source (rf s)) -> Forall legal cs -> stages s cs ps -> ps <> [] ->
  G 32 (op (head ps)) (merged st (StqDataPrf.tagno st (rf s)) cs).
Proof.
  intros A V. revert ps. induction V as [|c cs C V IH];intros [|p ps] K P;try contradiction.
  destruct K as [T [U K]]. pose proof (mask_value _ _ _ A C T) as M.
  set (k:=StqDataPrf.tagno st (rf s)) in *.
  change (G 32 (op (total p)) (Z.lor (term st k c) (merged st k cs))).
  destruct ps as [|q ps].
  - destruct cs;[|contradiction]. change (total p = masked p) in U. rewrite U.
    change (G 32 (op (masked p)) (Z.lor (term st k c) 0)). now rewrite Z.lor_0_r.
  - exact (ArbMerge.pair _ _ H _ _ _ _ _ U (IH _ K ltac:(discriminate)) M).
Qed.
Lemma marks s cs ps :
  proper 7 (StqDataPrf.source (rf s)) -> Forall legal cs -> stages s cs ps ->
  Forall2 (mark d st 1) (map (fun p => op (gate p)) ps) (map (hit st (StqDataPrf.tagno st (rf s))) cs).
Proof.
  intros A V. revert ps. induction V as [|c cs C V IH];intros [|p ps] T;try contradiction.
  - constructor.
  - destruct T as [S [_ R]]. constructor;[|exact (IH ps R)].
    exact (one d st (op (gate p)) _ (comparison _ _ _ A C S)).
Qed.
End Run.
End StqDataMerge.
