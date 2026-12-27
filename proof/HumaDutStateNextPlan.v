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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
Module StateNextPlan.
(* Oldest through newest are numbered 0..7. Each link list is in reverse
   age order so that the first enabled match takes precedence. *)
Record stage := Stage { same:link; hit_pin:link; out_pin:link }.
Record plan := Plan { regno:Z; previous:link; masked:link; stages:list stage; current:link }.
Definition src i c := nth i (sources c) (Tap 0 1 None 0 0).
Definition top init (l:list stage) := match l with []=>init | a::_=>out_pin a end.
Fixpoint wired r init n l : Prop :=
  match n,l with
  | O, [] => True
  | S i, a::tail =>
    drives (same a) 1 (test (node (key (src i rd_addr))) (RV.lit 5 r)) /\
    drives (hit_pin a) 1 (la (node (key (src i wen))) (op (same a))) /\
    drives (out_pin a) 32 (VExprCond (op (hit_pin a)) (node (key (src i rd_data))) (op (top init tail))) /\
    wired r init i tail
  | _,_ => False
  end.
Definition valid p :=
  atwidth (current p) 32 /\ atwidth (previous p) 32 /\
  drives (masked p) 32 (keep 32 (op (current p))) /\
  saves (previous p) 32 (masked p) /\
  wired (regno p) (previous p) 8 (stages p).
Definition after p := top (previous p) (stages p).
End StateNextPlan.
