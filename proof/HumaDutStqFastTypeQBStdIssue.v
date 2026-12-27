From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import Bus ReadZero.

From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutGprPermitPins.
Import WbRobMask GprPermitFast.
From Huma Require Import HumaDutStqFastTypeQBStdTree HumaDutStqFastTypeQBStdBus.
Import StqFastTypeQBStdTree.
Module B165 := StqFastTypeQBStdBus.
From Huma Require Import HumaDutStqFastTypeQBStdSlots.
Import StqFastTypeQBStdSlots.
From Huma Require Import HumaDutResultCheck.
Module StqFastTypeQBStdIssue.
Definition ports i:=nth i [
 (Merge (ReadZero.L 31317 247 114) (Merge (ReadZero.L 31315 222 223) (Merge (ReadZero.L 31313 218 240) (Merge (ReadZero.L 31311 217 8) (Merge (ReadZero.L 31309 197 297) (Merge (ReadZero.L 31307 196 401) (Merge (ReadZero.L 31305 195 36) (Merge (ReadZero.L 31303 193 37) (Merge (ReadZero.L 31301 190 547) (Merge (ReadZero.L 31299 186 11) (Merge (ReadZero.L 31297 163 209) (Merge (ReadZero.L 31295 162 81) (Merge (ReadZero.L 31293 161 134) (Merge (ReadZero.L 31291 160 84) (Merge (ReadZero.L 31289 156 1011) (Mask (ReadZero.L 31286 151 8) 0 (Tap 31264 16 (Some 0) 133 40))
 (Mask (ReadZero.L 31287 151 9) 1 (Tap 31264 16 (Some 1) 133 40)))
 (Mask (ReadZero.L 31290 151 10) 2 (Tap 31264 16 (Some 2) 133 40)))
 (Mask (ReadZero.L 31292 151 11) 3 (Tap 31264 16 (Some 3) 133 40)))
 (Mask (ReadZero.L 31294 151 12) 4 (Tap 31264 16 (Some 4) 133 40)))
 (Mask (ReadZero.L 31296 152 0) 5 (Tap 31264 16 (Some 5) 133 40)))
 (Mask (ReadZero.L 31298 152 1) 6 (Tap 31264 16 (Some 6) 133 40)))
 (Mask (ReadZero.L 31300 152 2) 7 (Tap 31264 16 (Some 7) 133 40)))
 (Mask (ReadZero.L 31302 152 3) 8 (Tap 31264 16 (Some 8) 133 40)))
 (Mask (ReadZero.L 31304 152 4) 9 (Tap 31264 16 (Some 9) 133 40)))
 (Mask (ReadZero.L 31306 152 5) 10 (Tap 31264 16 (Some 10) 133 40)))
 (Mask (ReadZero.L 31308 152 6) 11 (Tap 31264 16 (Some 11) 133 40)))
 (Mask (ReadZero.L 31310 152 7) 12 (Tap 31264 16 (Some 12) 133 40)))
 (Mask (ReadZero.L 31312 152 8) 13 (Tap 31264 16 (Some 13) 133 40)))
 (Mask (ReadZero.L 31314 152 9) 14 (Tap 31264 16 (Some 14) 133 40)))
 (Mask (ReadZero.L 31316 152 10) 15 (Tap 31264 16 (Some 15) 133 40)));
 (Merge (ReadZero.L 31374 268 382) (Merge (ReadZero.L 31372 268 21) (Merge (ReadZero.L 31370 267 588) (Merge (ReadZero.L 31367 265 17) (Merge (ReadZero.L 31365 250 1037) (Merge (ReadZero.L 31363 250 86) (Merge (ReadZero.L 31361 247 113) (Merge (ReadZero.L 31359 222 222) (Merge (ReadZero.L 31357 218 239) (Merge (ReadZero.L 31355 217 7) (Merge (ReadZero.L 31353 197 296) (Merge (ReadZero.L 31351 196 400) (Merge (ReadZero.L 31349 195 35) (Merge (ReadZero.L 31347 193 36) (Merge (ReadZero.L 31345 190 546) (Mask (ReadZero.L 31343 185 9) 0 (Tap 31273 16 (Some 0) 163 208))
 (Mask (ReadZero.L 31344 185 10) 1 (Tap 31273 16 (Some 1) 163 208)))
 (Mask (ReadZero.L 31346 185 11) 2 (Tap 31273 16 (Some 2) 163 208)))
 (Mask (ReadZero.L 31348 185 12) 3 (Tap 31273 16 (Some 3) 163 208)))
 (Mask (ReadZero.L 31350 185 13) 4 (Tap 31273 16 (Some 4) 163 208)))
 (Mask (ReadZero.L 31352 186 0) 5 (Tap 31273 16 (Some 5) 163 208)))
 (Mask (ReadZero.L 31354 186 1) 6 (Tap 31273 16 (Some 6) 163 208)))
 (Mask (ReadZero.L 31356 186 2) 7 (Tap 31273 16 (Some 7) 163 208)))
 (Mask (ReadZero.L 31358 186 3) 8 (Tap 31273 16 (Some 8) 163 208)))
 (Mask (ReadZero.L 31360 186 4) 9 (Tap 31273 16 (Some 9) 163 208)))
 (Mask (ReadZero.L 31362 186 5) 10 (Tap 31273 16 (Some 10) 163 208)))
 (Mask (ReadZero.L 31364 186 6) 11 (Tap 31273 16 (Some 11) 163 208)))
 (Mask (ReadZero.L 31366 186 7) 12 (Tap 31273 16 (Some 12) 163 208)))
 (Mask (ReadZero.L 31369 186 8) 13 (Tap 31273 16 (Some 13) 163 208)))
 (Mask (ReadZero.L 31371 186 9) 14 (Tap 31273 16 (Some 14) 163 208)))
 (Mask (ReadZero.L 31373 186 10) 15 (Tap 31273 16 (Some 15) 163 208)));
 (Merge (ReadZero.L 31431 285 98) (Merge (ReadZero.L 31429 279 495) (Merge (ReadZero.L 31427 278 625) (Merge (ReadZero.L 31425 277 18) (Merge (ReadZero.L 31423 270 338) (Merge (ReadZero.L 31421 269 443) (Merge (ReadZero.L 31419 268 381) (Merge (ReadZero.L 31416 268 20) (Merge (ReadZero.L 31414 267 587) (Merge (ReadZero.L 31412 265 16) (Merge (ReadZero.L 31410 250 1036) (Merge (ReadZero.L 31408 250 85) (Merge (ReadZero.L 31406 247 112) (Merge (ReadZero.L 31404 222 221) (Merge (ReadZero.L 31402 218 238) (Mask (ReadZero.L 31400 216 5) 0 (Tap 31283 16 (Some 0) 197 295))
 (Mask (ReadZero.L 31401 216 6) 1 (Tap 31283 16 (Some 1) 197 295)))
 (Mask (ReadZero.L 31403 216 7) 2 (Tap 31283 16 (Some 2) 197 295)))
 (Mask (ReadZero.L 31405 216 8) 3 (Tap 31283 16 (Some 3) 197 295)))
 (Mask (ReadZero.L 31407 216 9) 4 (Tap 31283 16 (Some 4) 197 295)))
 (Mask (ReadZero.L 31409 216 10) 5 (Tap 31283 16 (Some 5) 197 295)))
 (Mask (ReadZero.L 31411 216 11) 6 (Tap 31283 16 (Some 6) 197 295)))
 (Mask (ReadZero.L 31413 216 12) 7 (Tap 31283 16 (Some 7) 197 295)))
 (Mask (ReadZero.L 31415 216 13) 8 (Tap 31283 16 (Some 8) 197 295)))
 (Mask (ReadZero.L 31417 217 0) 9 (Tap 31283 16 (Some 9) 197 295)))
 (Mask (ReadZero.L 31420 217 1) 10 (Tap 31283 16 (Some 10) 197 295)))
 (Mask (ReadZero.L 31422 217 2) 11 (Tap 31283 16 (Some 11) 197 295)))
 (Mask (ReadZero.L 31424 217 3) 12 (Tap 31283 16 (Some 12) 197 295)))
 (Mask (ReadZero.L 31426 217 4) 13 (Tap 31283 16 (Some 13) 197 295)))
 (Mask (ReadZero.L 31428 217 5) 14 (Tap 31283 16 (Some 14) 197 295)))
 (Mask (ReadZero.L 31430 217 6) 15 (Tap 31283 16 (Some 15) 197 295)))] (Mask (ReadZero.L 0 0 0) 0 (Tap 0 1 None 0 0)).
Definition pages:=[133;151;152;156;160;161;162;163;185;186;190;193;195;196;197;216;217;218;222;247;250;265;267;268;269;270;277;278;279;285]%nat.

Local Definition page_mask := Eval vm_compute in
  let zs := map Z.of_nat pages in
  map (fun n=>existsb (Z.eqb (Z.of_nat n)) zs) (seq 0 (S (fold_right Nat.max O pages))).
Local Lemma verify_fast v :
  verify (cache pages) 165 current 16 v =
  verify (ResultCheck.cache page_mask) 165 current 16 v.
Proof.
  induction v;cbn [verify].
  - unfold proper_n,shape_b,drives_b. now rewrite !cache_ok,!ResultCheck.cache_ok.
  - rewrite IHv1,IHv2. unfold drives_b. now rewrite cache_ok,ResultCheck.cache_ok.
Qed.
Lemma checked : let f:=cache pages in forallb (fun i=>verify f 165 current 16 (ports i)) (seq 0 3)=true.
Proof.
  assert (E:(let f:=ResultCheck.cache page_mask in
      forallb (fun i=>verify f 165 current 16 (ports i)) (seq 0 3))=true)
    by (vm_compute;reflexivity).
  cbv zeta in *. rewrite forallb_forall in *. intros i I.
  rewrite verify_fast. exact (E i I).
Qed.
Lemma pins i : (i<3)%nat -> verify (cache pages) 165 current 16 (ports i)=true.
Proof. intro I. exact (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 3 0 i) ltac:(lia))). Qed.
Lemma turn d st i : observed d st -> (i<3)%nat -> hit st (ports i) 127 ->
 exists k, (k<16)%nat /\ route st (ports i) k /\ data st (current k) 127.
Proof.
 intros H I. exact (proj2 (recover _ _ H pages 165 current 16 127 (ports i)
  ltac:(auto) ltac:(lia) (fun j J=>proj1 (row j J)) (pins i I))).
Qed.
End StqFastTypeQBStdIssue.
