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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutPc. Import PhysicalPc.
From Huma Require Import HumaDutLdClass HumaDutResultRd.
From Huma Require Import HumaDutRobWrite HumaDutRobMask HumaDutWritePath HumaDutChecker
 HumaDutFetchLine HumaDutRobFlags HumaDutResultPath.
From Huma Require Import HumaDutSlotsBank0 HumaDutCapture0.
From Huma Require Import HumaDutNoWrite HumaDutResult HumaDutResultCommon HumaDutResultGraph
  HumaDutLdStep HumaDutWbBase HumaDutPrf.
Import NoWrite.
From Huma Require Import HumaDutRdDecode.
Import RdDecode.
Module RdPlan.
Import Result.
Local Notation pin := NoWrite.pin.
Record row := Row { size:nat; key:entry; extra:list (Z*bool); payload:Result.datum }.
(* The literal and operand mask identify an instruction. Additional guards
   belong to the CSR, load and jump paths. *)
Definition rows := [
  Row 3 (Entry 209402 111 28787 Code) [(223326,false)] (Normal (Tap 74574 64 (Some 0) 820 348));
  Row 3 (Entry 209404 112 24691 Code) [(98697,true)] (Normal (Tap 74574 64 (Some 0) 820 348));
  Row 4 (Entry 209413 113 20595 Code) [(223394,false);(98359,true)] (Normal (Tap 74574 64 (Some 0) 820 348));
  Row 3 (Entry 209426 114 12403 Code) [(98697,true)] (Normal (Tap 74574 64 (Some 0) 820 348));
  Row 3 (Entry 209427 115 8307 Code) [(98697,true)] (Normal (Tap 74574 64 (Some 0) 820 348));
  Row 4 (Entry 209438 116 4211 Code) [(96088,true);(98359,true)] (Normal (Tap 74574 64 (Some 0) 820 348));
  Row 2 (Entry 209496 122 33583155 Rtype) [] (Normal (Tap 64462 32 None 826 496));
  Row 2 (Entry 209511 123 33579059 Rtype) [] (Normal (Tap 62832 32 None 826 743));
  Row 2 (Entry 209517 124 33574963 Rtype) [] (Normal (Tap 61188 32 None 826 495));
  Row 2 (Entry 209522 125 33570867 Rtype) [] (Normal (Tap 59562 32 None 826 742));
  Row 2 (Entry 209537 126 33566771 Rtype) [] (Normal (Tap 53558 64 (Some 32) 826 353));
  Row 2 (Entry 209540 127 33562675 Rtype) [] (Normal (Tap 56715 65 (Some 32) 826 355));
  Row 2 (Entry 209545 128 33558579 Rtype) [] (Normal (Tap 55066 64 (Some 32) 826 354));
  Row 2 (Entry 209562 129 33554483 Rtype) [] (Normal (Tap 53558 64 (Some 0) 826 353));
  Row 2 (Entry 209587 133 28723 Rtype) [] (Normal (Tap 52433 32 None 826 352));
  Row 2 (Entry 209593 134 24627 Rtype) [] (Normal (Tap 51336 32 None 826 351));
  Row 2 (Entry 209608 135 1073762355 Rtype) [] (Normal (Tap 48894 32 None 826 350));
  Row 2 (Entry 209610 136 20531 Rtype) [] (Normal (Tap 46142 32 None 826 349));
  Row 2 (Entry 209617 137 16435 Rtype) [] (Normal (Tap 44104 32 None 826 348));
  Row 2 (Entry 209631 138 12339 Rtype) [] (Narrow 1 (Tap 215185 1 None 826 364));
  Row 2 (Entry 209633 139 8243 Rtype) [] (Narrow 1 (Tap 215240 1 None 826 366));
  Row 2 (Entry 209642 140 4147 Rtype) [] (Wide (P 36609 826 347));
  Row 2 (Entry 209655 141 1073741875 Rtype) [] (Normal (Tap 34807 32 None 826 346));
  Row 2 (Entry 209656 142 51 Rtype) [] (Normal (Tap 33484 32 None 826 345));
  Row 2 (Entry 209667 143 1073762323 Rtype) [] (Normal (Tap 31984 32 None 826 309));
  Row 2 (Entry 209679 144 20499 Rtype) [] (Normal (Tap 30473 32 None 826 308));
  Row 3 (Entry 209680 145 4115 Rtype) [] (Wide (P 28933 826 307));
  Row 2 (Entry 209693 146 28691 Code) [] (Normal (Tap 27331 32 None 826 306));
  Row 2 (Entry 209702 147 24595 Code) [] (Normal (Tap 25995 32 None 826 305));
  Row 2 (Entry 209703 148 16403 Code) [] (Normal (Tap 24425 32 None 826 304));
  Row 2 (Entry 209719 149 12307 Code) [] (Narrow 1 (Tap 22866 1 None 826 303));
  Row 2 (Entry 209726 150 8211 Code) [] (Narrow 1 (Tap 21407 1 None 826 302));
  Row 2 (Entry 209729 151 19 Code) [] (Normal (Tap 212477 32 None 826 343));
  Row 3 (Entry 209193 105 20483 Code) [(7237,false)] (Narrow 16 (Tap 7232 32 (Some 0) 826 489));
  Row 3 (Entry 209204 106 16387 Code) [(7237,false)] (Narrow 8 (Tap 7232 32 (Some 0) 826 489));
  Row 3 (Entry 209215 107 8195 Code) [(7237,false)] (Normal (Tap 7232 32 None 826 489));
  Row 3 (Entry 209216 108 4099 Code) [(7237,false)] (Extend 16 (Tap 10730 16 None 826 620) (Tap 7232 32 (Some 0) 826 489));
  Row 3 (Entry 209231 109 3 Code) [(7237,false)] (Extend 8 (Tap 7238 24 None 826 619) (Tap 7232 32 (Some 0) 826 489));
  Row 3 (Entry 209793 158 103 Code) [(215360,true)] (Normal (Tap 230705 32 None 109 846));
  Row 3 (Entry 211242 159 111 Short) [(215170,true)] (Normal (Tap 230705 32 None 109 846));
  Row 2 (Entry 211821 160 23 Short) [] (Normal (Tap 227995 32 None 468 5));
  Row 2 (Entry 211834 161 55 Short) [] (Normal (Tap 21386 32 None 465 217))].
Fixpoint gates st (gs:list (Z*bool)) (yes no:option datum) :=
  match gs with
  | [] => yes
  | (k,true)::tl => if flag st k then gates st tl yes no else no
  | (k,false)::tl => if flag st k then no else gates st tl yes no
  end.
Definition select st r next :=
  if flag st (pin (key r)) then gates st (extra r) (Some (payload r)) next else next.
Fixpoint prepend st ss tail :=
  match ss with
  | [] => tail
  | a::rest => let us := prepend st rest tail in ResultPath.step_at st a us :: us
  end.
Fixpoint linked st ss xs :=
  match xs with
  | [] => nth 0 (ResultPath.run st ss) None = None
  | r::tl =>
    (forall tail, nth 0 (prepend st (firstn (size r) ss) tail) None = select st r (nth 0 tail None)) /\
    linked st (skipn (size r) ss) tl
  end.
Lemma wiring st : linked st (skipn 3 program) rows.
Proof.
  cbv beta iota zeta delta [linked program rows skipn size firstn prepend ResultPath.step_at ResultPath.run Graph.cmd Result.id select key extra gates NoWrite.pin payload nth].
  repeat (apply conj;[intro;reflexivity|]);reflexivity.
Qed.
End RdPlan.
