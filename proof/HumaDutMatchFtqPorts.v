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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchPort HumaDutMatchFtq HumaDutStqPack.
Import MatchPort MatchFtq.
Module MatchFtqPorts.
Definition ports := [
  Port (L 177206 218 388) (L 177207 224 12) (L 177208 225 0) (L 177209 247 175) (L 177210 250 249) 364174 1852;
  Port (L 177224 218 789) (L 177225 227 12) (L 177226 228 0) (L 177227 247 198) (L 177228 250 266) 364184 1854;
  Port (L 177240 219 173) (L 177241 230 12) (L 177242 231 0) (L 177243 247 221) (L 177244 250 283) 364194 1856;
  Port (L 177256 219 578) (L 177259 233 12) (L 177260 234 0) (L 177261 247 244) (L 177262 250 300) 364204 1858;
  Port (L 177276 219 985) (L 177277 236 12) (L 177278 237 0) (L 177279 247 267) (L 177280 250 317) 364214 1860;
  Port (L 177294 220 408) (L 177295 239 12) (L 177296 240 0) (L 177297 247 290) (L 177298 250 334) 364224 1862;
  Port (L 177313 220 819) (L 177314 242 12) (L 177315 243 0) (L 177316 247 313) (L 177317 250 351) 364234 1864;
  Port (L 177329 221 256) (L 177330 245 12) (L 177331 246 0) (L 177332 247 336) (L 177333 250 368) 364244 1866].
Definition at_slot i := nth i ports (hd (Port (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) 0 0) ports).
Definition certified i := proper 6 (tag i 6) /\ proper 3 (FetchLine.off i) /\
  wired i 6 447 (StqPack.expr array) (at_slot i).
Lemma cert i : (i<8)%nat -> certified i.
Proof. intro I. do 8 (destruct i; [vm_compute; repeat constructor; discriminate|]);lia. Qed.
Lemma port_key st i : (i<8)%nat ->
  pick st 256 (FetchLine.ftq i) = bitSlice (word st (id (result (at_slot i)))) 130 386.
Proof. intro I. do 8 (destruct i; [reflexivity|]);lia. Qed.
End MatchFtqPorts.
