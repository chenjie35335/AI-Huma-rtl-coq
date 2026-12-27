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
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextValid HumaDutPtwNextKeep HumaDutPtwNextAligned.
From Huma Require Import HumaDutPtwNextControl HumaDutPtwNextTags HumaDutPtwNextClass.
Import PtwControl PtwTags PtwClass.
From Huma Require Import HumaDutPtwNextPayload HumaDutMatchFtqLogic.
From Huma Require HumaWalkPte HumaPtw.
Import PtwPayload.
From Huma Require Import HumaDutPtwNextResult.
From Huma Require HumaPtwAccess.
From Huma Require Import HumaDutPtwNextAccess.
Import PtwAccess.
From Coq Require Import btauto.Btauto.
From Huma Require Import HumaDutPtwNextData.
Import PtwData.
Module PtwLanes.
Definition port90536 := Lane
  (L 90525 32 421) (L 90526 94 707) (L 90527 104 726) (L 90528 32 422)
  (L 90529 94 708) (L 90531 104 612) (L 90532 108 104) (L 90533 114 789)
  (L 90533 114 789) (L 90534 118 394) (L 90535 121 378) (L 90536 124 177).
Definition port91083 := Lane
  (L 91072 32 423) (L 91073 94 709) (L 91074 104 727) (L 91076 32 424)
  (L 91077 94 710) (L 91078 104 613) (L 91079 108 105) (L 91080 114 790)
  (L 91080 114 790) (L 91081 118 395) (L 91082 121 379) (L 91083 124 178).
Definition port91629 := Lane
  (L 91618 32 425) (L 91619 94 711) (L 91620 104 728) (L 91621 32 426)
  (L 91622 94 712) (L 91623 104 614) (L 91624 108 106) (L 91625 114 791)
  (L 91625 114 791) (L 91627 118 396) (L 91628 121 380) (L 91629 124 179).
Definition port92157 := Lane
  (L 92146 32 427) (L 92147 94 713) (L 92148 104 729) (L 92149 32 428)
  (L 92150 94 714) (L 92151 104 615) (L 92152 108 107) (L 92154 114 792)
  (L 92154 114 792) (L 92155 118 397) (L 92156 121 381) (L 92157 124 180).
Definition port92700 := Lane
  (L 92687 32 429) (L 92689 94 715) (L 92690 104 616) (L 92691 32 430)
  (L 92692 94 716) (L 92693 104 617) (L 92694 108 84) (L 92695 114 772)
  (L 92696 118 378) (L 92697 121 359) (L 92699 124 164) (L 92700 129 685).
Definition port93240 := Lane
  (L 93228 32 431) (L 93229 94 717) (L 93230 104 618) (L 93231 32 432)
  (L 93232 94 718) (L 93233 104 619) (L 93234 108 85) (L 93235 114 773)
  (L 93236 118 379) (L 93237 121 360) (L 93239 124 165) (L 93240 129 686).
Definition port93975 := Lane
  (L 93959 32 436) (L 93961 94 720) (L 93962 104 627) (L 93963 32 437)
  (L 93964 94 721) (L 93966 104 628) (L 93967 108 86) (L 93969 114 774)
  (L 93971 118 380) (L 93972 121 361) (L 93974 124 166) (L 93975 129 687).
Definition ld_ports := [port90536;port91083;port91629;port92157].
Definition st_ports := [port92700;port93240;port93975].
Definition lanes (store:bool) := if store then st_ports else ld_ports.
Definition ids (store:bool) := if store then [92700;93240;93975] else [90536;91083;91629;92157].
Lemma wiring store : map (fun l=>id (fault l)) (lanes store)=ids store /\
  Forall (route store) (lanes store).
Proof.
  destruct store;split;try reflexivity;
  repeat (constructor;[vm_compute;repeat split|]);constructor.
Qed.
Lemma fault_policy d st store mode k :
  observed d st -> In k (ids store) -> effective st false=PA.mode_code mode ->
  flag st k=denied st false (access store) mode.
Proof.
  intros H I M. destruct (wiring store) as [E W]. rewrite <-E in I.
  destruct (proj1 (in_map_iff _ _ _) I) as [l [<- L]].
  exact (test _ _ _ _ _ H (proj1 (Forall_forall _ _) W l L) M).
Qed.
Theorem response start env snaps j mode store k :
  DutTrace.legal start env snaps (S j) ->
  let st:=fst (snaps (S j)) in
  PtwValid.ready st PtwValid.data_c=true -> In k (ids store) ->
  effective st false=PA.mode_code mode ->
  flag st k=expected st false (access store) mode.
Proof.
  intros L st R I M. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  exact (eq_trans (fault_policy _ _ _ _ _ H I M) (proj2 (permission _ _ _ _ false (access store) mode L R))).
Qed.
End PtwLanes.
