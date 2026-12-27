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
Module StqDataPath.
Record producer := Producer { v:option tap; a:tap; x:option tap }.
Definition full k w := Tap (id k) w None (page k) (idx k).
Definition registered c := Producer (Some (wen c)) (full (address c) 7) (Some (full (payload c) 32)).
Definition delayed := map registered ports.
Definition optional n o := match o with Some t => tap_expr n t | None => RV.lit n 0 end.
Definition ok n o := match o with Some t => proper n t | None => True end.
Definition legal c := ok 1 (v c) /\ proper 7 (a c) /\ ok 32 (x c).
Lemma delayed_ok : Forall legal delayed.
Proof.
  unfold delayed. pose proof Arb.checked as C. induction C as [|c cs [V [A P]] X I];constructor;auto.
  exact (conj V (conj (conj A eq_refl) (conj P eq_refl))).
Qed.
Definition test s c p :=
  drives (cmp p) 1 (VExprBinOp VBinEq (tap_expr 7 (a c)) (tap_expr 7 (StqDataPrf.source (rf s)))) /\
  drives (gate p) 1 (la (optional 1 (v c)) (op (cmp p))) /\
  drives (masked p) 32 (VExprBinOp VBinBAnd (optional 32 (x c)) (fill (op (gate p)))).
Fixpoint stages s cs ps :=
  match cs,ps with
  | [],[] => True
  | c::cs,p::ps => test s c p /\ combine p ps /\ stages s cs ps
  | _,_ => False end.
Definition pack27 es :=
  match es with
  | [a;b;c;d;e;f;g;h;i;j;k;l;m;n;o;p;q;r;s;t;u;v;w;x;y;z;zz] =>
    join 27 16 (join 11 8 (join 3 2 a (join 2 1 b c)) (Select.tree 1 d e f g h i j k))
     (join 16 8 (Select.tree 1 l m n o p q r s) (Select.tree 1 t u v w x y z zz))
  | _ => RV.lit 1 0 end.
Definition wired s cs ps pack (en val:Stq.pin) :=
  Stq.drives en 1 (VExprUniOp VUniOr (pack (map (fun p => op (gate p)) ps))) /\
  Stq.id val = id (head ps) /\ stages s cs ps.
Definition first s ps := wired s delayed ps Arb.packed (match1 s) (value1 s).
Definition second s cs ps := wired s cs ps pack27 (match2 s) (value2 s).
End StqDataPath.
