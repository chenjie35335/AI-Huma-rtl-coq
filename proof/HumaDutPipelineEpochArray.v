From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutStqWrite HumaDutExMulCapture HumaDutCapture HumaDutLdOwnerRead
 HumaDutNpcDeepLdState HumaDutResultCheck HumaDutShiftCheck HumaDutExDivZero.
Import ExMulCapture.
Module PipelineEpochArray.
Import ArbBus.
Definition taps:=[129873;130287;130701;131116;131514;131919;132332;132708;133088;133486;133871;134309;134745;135143;135530;135929;136311;136743;137181;137588;137972;138371;138759;139179;139615;140025;140420;140817;141210;141615;142051;142478;142871;143259;143660;144050;144485;144920;145323;145702;146105;146490;146928;147362;147763;148146;148545;148927;149363;149799;150202;150590;150988;151373;151799;152234;152644;153040;153442;153844;154250;154652;155056;155511].
Definition src q:=ReadZero.L (nth (Z.to_nat q) taps 0) (Z.to_nat 806) (Z.to_nat (579+q)).
Definition dst q:=let n:=LdOwnerRead.ff q 3 in if n<?246510 then ReadZero.L n (Z.to_nat 855) (Z.to_nat (n-244851))
 else ReadZero.L n (Z.to_nat 856) (Z.to_nat (n-246510)).
Fixpoint tree (fuel:nat) (q:Z):=match fuel with
 | O=>Wire 4 (direct (src q) 4)
 | S n=>Cat (tree n q) (tree n (q+2^Z.of_nat n)) end.
Definition bank:=tree 6 0.
Definition cache:=ResultCheck.cache (map (fun i=>Nat.eqb i 806 || Nat.eqb i 855 || Nat.eqb i 856) (seq 0 857)).
Definition check i:=let q:=Z.of_nat i in
 NpcDeepLdState.latch_b cache (dst q) 4 (op (src q)) && ShiftCheck.widthb cache (src q) 4 &&
 match field bank ((63-q)*4) 4 with
 | Some (Some a)=>(key a=?id (src q)) && match offset a with None=>true|_=>false end
 | _=>false end.
Lemma certified:forallb check (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma available:valid bank.
Proof. exact (ExDivZero.good _ bank (ExDivZero.prepared [(806,map (fun n=>579+Z.of_nat n) (seq 0 64))]) ltac:(vm_compute;reflexivity)). Qed.
Definition item st q:=Z.shiftr (val st bank mod 2^256) ((63-q)*4) mod 2^4.
Lemma value_at d st q:observed d st -> 0<=q<64 -> item st q=word st (id (src q)).
Proof.
 intros H B. pose proof (proj1 (forallb_forall _ _) certified (Z.to_nat q) ltac:(apply in_seq;lia)) as X.
 unfold check in X. rewrite Z2Nat.id in X by lia. cbv zeta in X.
 apply andb_prop in X as [_ X]. destruct (field bank _ _) as [[t|]|] eqn:F;try discriminate.
 apply andb_prop in X as [Y Z0]. apply Z.eqb_eq in Y. destruct (offset t) eqn:O;try discriminate.
 pose proof (slice d st bank ((63-q)*4) 4 _ H available ltac:(lia) ltac:(lia)
   ltac:(change ((63-q)*4+4<=256);lia) F) as P.
 unfold read,pick in P. rewrite O,Y in P.
 pose proof (proj1 (evaluate _ _ _ H available)) as V.
 change (0<=val st bank<2^256) in V.
 unfold item. rewrite (Z.mod_small _ _ V). rewrite <- P. unfold StqWrite.cut.
 rewrite bitSlice_alt by lia. unfold bitSlice'. replace ((63-q)*4+4-(63-q)*4) with 4 by lia.
 rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Lemma saved init env s j q:DutTrace.legal init env s (S j) -> 0<=q<64 ->
 word (fst(s(S j))) (LdOwnerRead.ff q 3)=item (fst(s j)) q.
Proof.
 intros L B. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 pose proof (proj1 (forallb_forall _ _) certified (Z.to_nat q) ltac:(apply in_seq;lia)) as X.
 unfold check in X. rewrite Z2Nat.id in X by lia. cbv zeta in X.
 destruct (proj1 (andb_true_iff _ _) (proj1 (andb_prop _ _ X))) as [Y W].
 apply NpcDeepLdState.latch_ok in Y. apply ShiftCheck.width_ok in W.
 assert (V:Capture.ff 4 (direct (dst q) 4) (direct (src q) 4)) by
   (split;[reflexivity|split;[lia|split;[split;[exact W|reflexivity]|exact Y]]]).
 pose proof (Capture.capture _ _ _ H U _ _ _ V) as C.
 change (word (fst(s(S j))) (id (dst q))=word (fst(s j)) (id (src q))) in C.
 rewrite (value_at _ _ _ H B). unfold dst in C. destruct (LdOwnerRead.ff q 3<?246510);exact C.
Qed.
End PipelineEpochArray.
