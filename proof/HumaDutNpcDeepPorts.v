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
From Huma Require Import HumaDutFtqPcBank HumaDutFtqPcIndex HumaDutFtqPcRead HumaDutRobDoneIssueData.
Import FtqPcBank FtqPcIndex FtqPcRead.
From Huma Require Import HumaDutNpcDeepIndex HumaDutNpcDeepRelay HumaDutDest HumaDutCapture HumaDutCapture0
  HumaDutStqPack HumaDutPclenBank HumaDutPclenRead HumaDutMatchFtqRead HumaDutMatchPort.
Module NpcDeepPorts.
Import NpcDeepIndex.
Definition issue (l:bool) n := Tap (RobIssueData.channel l) 165
  (Some (if n =? 6 then 131 else 128)) (if l then 320 else 296) (if l then 19 else 64).
Definition commit i n := if n =? 6 then MatchPort.tag i 6 else FetchLine.off i.
Lemma ready l n : n=3 \/ n=6 -> proper n (issue l n).
Proof. destruct l;intros [->| ->];vm_compute;repeat constructor;discriminate. Qed.
Lemma proper_commit i : (i<8)%nat -> forall n, n=3 \/ n=6 -> proper n (commit i n).
Proof. intro I. destruct (PclenRead.cert _ I) as (A&B&_). intros n [->| ->];[exact B|exact A]. Qed.
Definition bru (l:bool) := if l then ((Port (L 130019 324 40) (L 130026 328 88) (L 129963 328 85) (L 129968 333 36) (L 129974 338 157) 362746 442),
    (Port (L 129950 324 39) (L 129975 328 84) (L 129978 342 282) (L 129979 345 225) (L 129980 348 133) 362748 444)) else ((Port (L 129930 296 905) (L 129933 301 135) (L 129839 301 132) (L 129848 304 314) (L 129856 307 204) 362736 432),
    (Port (L 129834 296 904) (L 129865 301 131) (L 129874 312 129) (L 129882 320 55) (L 129890 324 44) 362738 434)).
Definition lengths (l:bool) := if l then (Port (L 130019 324 40) (L 130026 328 88) (L 130003 328 87) (L 130006 333 38) (L 130012 338 159) 362752 448) else (Port (L 129930 296 905) (L 129933 301 135) (L 129920 301 134) (L 129923 304 316) (L 129924 307 206) 362742 438).
Definition bit_out (l:bool) := if l then (L 130016 342 284) else (L 129925 312 131).
Definition slots := [
  ((Port (L 130326 218 369) (L 130333 222 277) (L 130225 222 274) (L 130235 247 161) (L 130244 250 239) 362762 458),
    (Port (L 130197 218 368) (L 130248 222 273) (L 130249 251 87) (L 130252 266 50) (L 130260 267 632) 362764 460));
  ((Port (L 130407 218 770) (L 130415 225 20) (L 130347 225 17) (L 130349 247 184) (L 130359 250 256) 362770 466),
    (Port (L 130342 218 769) (L 130368 225 16) (L 130373 251 116) (L 130374 266 63) (L 130379 267 640) 362772 468));
  ((Port (L 130545 219 154) (L 130552 228 20) (L 130440 228 17) (L 130445 247 207) (L 130455 250 273) 362778 474),
    (Port (L 130429 219 153) (L 130464 228 16) (L 130473 251 145) (L 130480 266 76) (L 130488 267 648) 362780 476));
  ((Port (L 130727 219 559) (L 130728 231 20) (L 130594 231 17) (L 130602 247 230) (L 130608 250 290) 362786 482),
    (Port (L 130574 219 558) (L 130618 231 16) (L 130627 251 174) (L 130638 266 89) (L 130648 267 656) 362788 484));
  ((Port (L 130807 219 966) (L 130808 234 20) (L 130750 234 17) (L 130751 247 253) (L 130753 250 307) 362794 490),
    (Port (L 130739 219 965) (L 130757 234 16) (L 130761 251 203) (L 130762 266 102) (L 130764 267 664) 362796 492));
  ((Port (L 130936 220 389) (L 130940 237 20) (L 130830 237 17) (L 130837 247 276) (L 130842 250 324) 362802 498),
    (Port (L 130819 220 388) (L 130844 237 16) (L 130852 251 232) (L 130855 266 115) (L 130857 267 672) 362804 500));
  ((Port (L 131109 220 800) (L 131117 240 20) (L 130975 240 17) (L 130981 247 299) (L 130986 250 341) 362810 506),
    (Port (L 130958 220 799) (L 130992 240 16) (L 130999 251 261) (L 131007 266 128) (L 131016 267 680) 362812 508));
  ((Port (L 131215 221 237) (L 131218 243 20) (L 131149 243 17) (L 131151 247 322) (L 131152 250 358) 362818 514),
    (Port (L 131140 221 236) (L 131154 243 16) (L 131162 251 290) (L 131166 266 141) (L 131167 267 688) 362820 516))].
Definition retired i := nth i slots (bru false).
Definition pair tag t := wired tag 6 256 vector (fst t) /\ wired tag 3 32 (op (result (fst t))) (snd t).
Definition default_inputs := match nth_error inputs 0 with
  | Some raw => match RV.decode raw with Some xs => xs | None => [] end | None => [] end.
Lemma inp n : nth_error default_inputs n = row_at inputs 0 n.
Proof.
  unfold row_at,default_inputs. destruct (nth_error inputs 0) as [s|];[destruct (RV.decode s)|];try reflexivity;destruct n;reflexivity.
Qed.
Local Opaque row_at.
Definition input_id n :=
  match nth_error default_inputs n with Some (RV.Eqn k _ _ None _) => Some k | _ => None end.
Definition read_at l := row_at cells (ReadZero.page l) (idx l).
Definition found p :=
  (read_at (index p), read_at (allowed p), read_at (raw p), read_at (mid p), read_at (result p),
   input_id (pos p), input_id (S (pos p))).
Definition drive l w e := Some (assignment (id l) w e).
Definition expected tag n w bank p := (
  drive (index p) (n+1) (inv tag n),
  drive (allowed p) 1 (bound (id (index p)) n),
  drive (raw p) w (shift n w bank p),
  drive (mid p) w (VExprCond (op (allowed p)) (op (raw p)) (node (fill p))),
  drive (result p) w (VExprCond (upper (id (index p)) n) (op (mid p)) (node (fill p + 1))),
  Some (fill p),Some (fill p+1)).
Lemma input_ok n k : input_id n = Some k -> input_at k 0 n.
Proof.
  unfold input_id,input_at. rewrite inp. destruct (row_at inputs 0 n) as [[j w f [a|] x]|];congruence.
Qed.
Lemma verify tag n w bank p : found p = expected tag n w bank p -> wired tag n w bank p.
Proof.
  intro E.
  pose proof (f_equal snd E) as H. apply (f_equal fst) in E.
  pose proof (f_equal snd E) as G. apply (f_equal fst) in E.
  pose proof (f_equal snd E) as F. apply (f_equal fst) in E.
  pose proof (f_equal snd E) as D. apply (f_equal fst) in E.
  pose proof (f_equal snd E) as C. apply (f_equal fst) in E.
  pose proof (f_equal snd E) as B. pose proof (f_equal fst E) as A.
  cbn [fst snd found expected] in A,B,C,D,F,G,H.
  exact (conj A (conj B (conj C (conj D (conj F (conj (input_ok _ _ G) (input_ok _ _ H))))))).
Qed.
Definition read_pair t := (found (fst t),found (snd t)).
Definition plan tag t := (expected tag 6 256 vector (fst t),expected tag 3 32 (op (result (fst t))) (snd t)).
Lemma accept tag t : read_pair t = plan tag t -> pair tag t.
Proof.
  unfold read_pair,plan. intro E.
  exact (conj (verify _ _ _ _ _ (f_equal fst E)) (verify _ _ _ _ _ (f_equal snd E))).
Qed.
Lemma wired_issue l : pair (issue l) (bru l).
Proof. apply accept. destruct l;vm_compute;reflexivity. Qed.
Lemma table : map (fun i=> read_pair (retired i)) (seq O 8) =
  map (fun i=> plan (commit i) (retired i)) (seq O 8).
Proof. vm_compute. reflexivity. Qed.
Lemma wired_commit i : (i<8)%nat -> pair (commit i) (retired i).
Proof.
  intro I. apply accept. pose proof (f_equal (fun xs=>nth_error xs i) table) as E.
  cbv beta in E. rewrite !nth_error_map,nth_error_seq,(proj2 (Nat.ltb_lt _ _) I) in E.
  exact (f_equal (fun o=>match o with Some t=>t | None=>read_pair (retired i) end) E).
Qed.
Lemma wired_bit l :
  wired (issue l) 6 8 (StqPack.expr PclenBank.array) (lengths l) /\
  drives (bit_out l) 1 (PclenRead.extract (op (result (lengths l))) (tap_expr 3 (issue l 3))).
Proof. split;[apply verify|];destruct l;vm_compute;reflexivity. Qed.
Lemma issuing d st l : observed d st -> routed d st -> NpcDeepRelay.pc st l = pc (issue l) st.
Proof.
  intros H U. destruct (wired_issue l) as [P Q]. pose proof (read _ (ready l) _ _ H _ _ U P Q) as E.
  destruct l;exact E.
Qed.
Lemma retiring d st i : observed d st -> routed d st -> (i<8)%nat ->
  Capture.prior st i HumaDutSlotsBank0.pc pc_in = pc (commit i) st.
Proof.
  intros H U I. destruct (wired_commit i I) as [P Q].
  pose proof (read _ (proper_commit i I) _ _ H _ _ U P Q) as E.
  do 8 (destruct i;[exact E|]);lia.
Qed.
End NpcDeepPorts.
