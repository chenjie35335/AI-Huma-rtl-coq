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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutRobDone HumaDutRobDoneLanes HumaDutRobDonePrefix
 HumaDutPriority HumaDutLdEnable HumaDutEdge.
Module StqFastTypeRetire.
Import RobFlags.
Record path := Path { extra : pin; faults_in : faults; merged : pin; result : pin }.
Definition wired i r := ok i (faults_in r) /\
 located (pg (extra r)) (ix (extra r)) (id (extra r)) 1 /\
 drives (merged r) 1 (VExprBinOp VBinBOr (refpin (extra r)) (refpin (fault (faults_in r)))) /\
 drives (result r) 1 (VExprBinOp VBinBOr (refpin (merged r)) (field i 5)).
Definition ctrl := Path (P 89874 267 630) (Faults (P 89890 218 295) (P 89891 222 266) (P 89892 247 156) (P 89893 218 296) (P 89894 250 235)) (P 89875 268 60) (P 89876 268 463).
Definition line i := nth i [
  Path (P 58201 267 623) (Faults (P 58202 218 279) (P 58203 222 259) (P 58204 247 149) (P 58205 218 280) (P 58206 250 227)) (P 58208 268 54) (P 58209 268 458);
  Path (P 58233 267 639) (Faults (P 58234 218 692) (P 58235 225 10) (P 58236 247 179) (P 58237 218 693) (P 58238 250 253)) (P 58239 268 69) (P 58240 268 467);
  Path (P 58265 267 647) (Faults (P 58266 219 76) (P 58268 228 10) (P 58269 247 202) (P 58270 219 77) (P 58271 250 270)) (P 58272 268 76) (P 58273 268 471);
  Path (P 58297 267 655) (Faults (P 58298 219 481) (P 58299 231 10) (P 58300 247 225) (P 58301 219 482) (P 58302 250 287)) (P 58303 268 83) (P 58304 268 475);
  Path (P 58329 267 663) (Faults (P 58330 219 888) (P 58331 234 10) (P 58332 247 248) (P 58333 219 889) (P 58334 250 304)) (P 58335 268 90) (P 58336 268 479);
  Path (P 58360 267 671) (Faults (P 58361 220 311) (P 58362 237 10) (P 58363 247 271) (P 58364 220 312) (P 58365 250 321)) (P 58366 268 97) (P 58367 268 483);
  Path (P 58392 267 679) (Faults (P 58393 220 722) (P 58394 240 10) (P 58395 247 294) (P 58396 220 723) (P 58397 250 338)) (P 58398 268 104) (P 58399 268 487);
  Path (P 58423 267 687) (Faults (P 58424 221 159) (P 58425 243 10) (P 58426 247 317) (P 58427 221 160) (P 58428 250 355)) (P 58429 268 111) (P 58431 268 491)] ctrl.
Lemma pins i : (i<8)%nat -> wired i (line i) /\ id (result (line i)) = RobPermit.flush (RobPermit.names i).
Proof. do 8 (destruct i;[intro;vm_compute;repeat constructor|]);lia. Qed.
Lemma gates d st i r : observed d st -> (i<8)%nat -> wired i r ->
 flag st (id (result r)) = (flag st (id (extra r)) || exceptions st i || on st i 5).
Proof.
 intros H I (A & B & C & D).
 pose proof (fault_logic d st H i _ I A) as M.
 pose proof (tap_bit d st H _ _ _ B) as E.
 pose proof (either d st H _ _ _ _ _ C E M) as X.
 exact (ReadRoute.bit_value _ _ _ _ (either d st H _ _ _ _ _ D X (field_at d st H i 5 I ltac:(lia)))).
Qed.
Theorem clean start env snapshots j i :
 DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
 let st:=fst (snapshots j) in Priority.event (env j) (env (S j)) st i ->
 LdEnable.trap st=false -> exceptions st i = false.
Proof.
 intros L I st E T.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (RobDone.event _ _ _ _ _ L E) as (_ & _ & _ & _ & M & Q).
 apply orb_false_iff in T as [A B].
 destruct (flag st 58453) eqn:K.
 - specialize (Q K). destruct Q as [-> _].
   pose proof (gates d st O ctrl H I ltac:(vm_compute;repeat constructor)) as D.
   change (id (result ctrl)) with 89876 in D.
   unfold CsrIrq.synchronous in B. rewrite K,D,(control_logic d st H) in B.
   destruct (exceptions st O);[rewrite orb_true_r in B;discriminate|reflexivity].
 - assert (U:RobDone.single st=false) by (unfold RobDone.single;now rewrite A,K).
   destruct (proj2 (M U) i (Nat.le_refl i)) as [[[_ F] _] _].
   destruct (pins i I) as [V W].
   fold st in F. rewrite <- W,(gates d st _ _ H I V),!orb_false_iff in F. tauto.
Qed.
End StqFastTypeRetire.
