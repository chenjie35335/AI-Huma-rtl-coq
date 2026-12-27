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
From Huma Require Import HumaDutStateNextPlan.
Import StateNextPlan.
Module StateNextReplay2.
Definition plans := [
  Plan 9 (L 234195 847 873) (L 354983 116 406) [
    Stage (L 174137 13 379) (L 174138 57 11) (L 354771 156 473);
    Stage (L 174135 13 347) (L 174136 56 421) (L 354772 133 760);
    Stage (L 174133 13 315) (L 174134 56 389) (L 354773 132 132);
    Stage (L 174131 13 283) (L 174132 56 357) (L 354774 130 43);
    Stage (L 174128 13 251) (L 174130 56 325) (L 354775 125 220);
    Stage (L 174126 13 219) (L 174127 56 293) (L 354776 122 674);
    Stage (L 174124 13 187) (L 174125 56 261) (L 354777 120 111);
    Stage (L 174122 13 155) (L 174123 56 229) (L 354778 116 387)] (L 174121 110 487);
  Plan 10 (L 234165 847 843) (L 354533 116 407) [
    Stage (L 174163 13 380) (L 174164 57 12) (L 354333 156 472);
    Stage (L 174161 13 348) (L 174162 56 422) (L 354334 133 759);
    Stage (L 174159 13 316) (L 174160 56 390) (L 354335 132 131);
    Stage (L 174157 13 284) (L 174158 56 358) (L 354336 130 42);
    Stage (L 174155 13 252) (L 174156 56 326) (L 354337 125 219);
    Stage (L 174152 13 220) (L 174153 56 294) (L 354338 122 673);
    Stage (L 174150 13 188) (L 174151 56 262) (L 354339 120 110);
    Stage (L 174148 13 156) (L 174149 56 230) (L 354340 116 386)] (L 174147 110 488);
  Plan 11 (L 234166 847 844) (L 354095 116 408) [
    Stage (L 174189 13 381) (L 174190 57 13) (L 353914 156 471);
    Stage (L 174187 13 349) (L 174188 56 423) (L 353915 133 758);
    Stage (L 174185 13 317) (L 174186 56 391) (L 353916 132 130);
    Stage (L 174183 13 285) (L 174184 56 359) (L 353917 130 41);
    Stage (L 174181 13 253) (L 174182 56 327) (L 353918 125 218);
    Stage (L 174178 13 221) (L 174179 56 295) (L 353919 122 672);
    Stage (L 174176 13 189) (L 174177 56 263) (L 353920 120 109);
    Stage (L 174174 13 157) (L 174175 56 231) (L 353921 116 385)] (L 174173 110 489);
  Plan 12 (L 234167 847 845) (L 353681 116 409) [
    Stage (L 174215 13 382) (L 174216 57 14) (L 353470 156 470);
    Stage (L 174213 13 350) (L 174214 56 424) (L 353471 133 757);
    Stage (L 174211 13 318) (L 174212 56 392) (L 353472 132 129);
    Stage (L 174209 13 286) (L 174210 56 360) (L 353473 130 40);
    Stage (L 174207 13 254) (L 174208 56 328) (L 353474 125 217);
    Stage (L 174204 13 222) (L 174206 56 296) (L 353475 122 671);
    Stage (L 174202 13 190) (L 174203 56 264) (L 353476 120 108);
    Stage (L 174200 13 158) (L 174201 56 232) (L 353477 116 384)] (L 174199 110 490)].
Lemma checked : Forall StateNextPlan.valid plans.
Proof. do 4 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
End StateNextReplay2.
