From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.
From Huma Require Import HumaDutCapture.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchFtqLogic HumaDutStqWrite.
From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutGprPermitPins.
Import WbRobMask GprPermitFast.
From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoBus.
Import StqFastTypeAmoTree.
Module B165 := StqFastTypeAmoBus.
From Huma Require Import HumaDutStqFastTypeAmoSlots HumaDutStqFastTypeAmoCond
 HumaDutStqFastTypeAmoWrite HumaDutStqFastTypeAmoWire.

From Huma Require Import HumaDutStqFastTypeAmoEdge.

From Huma Require Import HumaDutStqFastTypeQBWidthGate HumaDutPclenFifoBus.
Module NpcDeepStaTlbRsRow.
Import StqFastTypeAmoSlots StqFastTypeAmoCond StqFastTypeAmoWire.
Section Header.
Variable b:bool.
Local Notation rsAt := (if b then 151 else 125).
Local Notation rsLen := (if b then 7 else 1).
Lemma bounds : 123<=rsAt /\ rsAt+rsLen<=165 /\ 0<rsLen.
Proof. destruct b;lia. Qed.
Definition cell i:=loc (entry i) (if b then 20 else 17).
Definition ff_b (f:lookup_fn) l m :=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k w true None e) =>
    (k=?id l) && (w=?rsLen) && same e (RV.resize rsLen (tap_expr rsLen (t m 165 rsAt)))
 | _=>false end.
Lemma ff_ok ps l m : ff_b (cache ps) l m=true ->
 row_at cells (ReadZero.page l) (idx l)=Some (RV.Eqn (id l) rsLen true None
  (RV.resize rsLen (tap_expr rsLen (t m 165 rsAt)))).
Proof.
 unfold ff_b. rewrite cache_ok. destruct (row_at _ _ _) as [[k w [] [u|] e]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] A]. now rewrite (same_ok _ _ A).
Qed.

Local Definition connection f i := ff_b f (cell i) (dst (item i)).
End Header.
Section Key.
Variable b:bool.
Local Notation rsAt := (if b then 151 else 125).
Local Notation rsLen := (if b then 7 else 1).
Local Notation cell := (cell b).
Local Notation bounds := (bounds b).
Local Notation ff_ok := (ff_ok b).
Lemma checked : let f:=cache [852;853]%nat in forallb (connection b f) (seq 0 64)=true.
Proof. destruct b;vm_compute;reflexivity. Qed.
Lemma normal i: Capture.shifted rsLen (t (dst (item i)) 165 rsAt)=false.
Proof. destruct b;reflexivity. Qed.
Lemma capture i : (i<64)%nat ->
 let l:=cell i in Capture.ff rsLen (Tap (id l) rsLen None (ReadZero.page l) (idx l)) (t (dst (item i)) 165 rsAt).
Proof.
 intro I. pose proof bounds as B. pose proof (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 64 0 i) ltac:(lia))) as X.
 destruct (wires _ I) as (_&_&_&_&E&_).
 unfold connection in X.
 split;[reflexivity|]. split;[lia|]. unfold Capture.rhs,Capture.len. rewrite normal. split;[|exact (ff_ok _ _ _ X)].
 split;[exact (width_of _ _ _ E)|cbn;lia].
Qed.
Lemma old i : (i<64)%nat -> B165.field (current i) rsAt rsLen =
 Some (Some (Tap (id (cell i)) rsLen None (ReadZero.page (cell i)) (idx (cell i)))).
Proof. intro I. unfold cell. destruct b;reflexivity. Qed.

Lemma present d st i r : observed d st -> (i<64)%nat -> 0<=r<rsLen ->
 Z.testbit (B165.val st (current i)) (rsAt+r) = Z.testbit (word st (id (cell i))) r.
Proof.
 intros H I N. pose proof bounds as R. destruct (row _ I) as [[X W] _].
 rewrite Z.add_comm, <- (PclenFifoBus.cut _ rsAt rsLen _ ltac:(lia) N).
 rewrite (B165.slice _ _ (current i) rsAt rsLen _ H X ltac:(lia) ltac:(lia) ltac:(lia) (old _ I)). reflexivity.
Qed.
Lemma and_iff_r (P:Prop) : (true=true /\ P) <-> P.
Proof. intuition. Qed.
Lemma edge start env s j i r :
 DutTrace.legal start env s (S j) -> (i<64)%nat -> 0<=r<rsLen ->
 let st:=fst (s j) in
 data (fst (s (S j))) (current i) (rsAt+r) <->
 MatchDecodeBus.powered (env j)=true /\
 (if StqFastTypeAmoEdge.update st i then hit st (StqFastTypeAmoWrite.ports i) (rsAt+r)
 else data st (current i) (rsAt+r)).
Proof.
 intros L I N st. pose proof bounds as R. destruct (wires i I) as (E&W&D&V&F&_).
 destruct (Frame.at_edge _ _ _ _ L) as [e H]. unfold data. rewrite (present _ _ _ r H I N).
 destruct (DutEdge.at_edge _ _ _ _ L) as [u [G U]].
 set (x:=item i) in *.
 assert (A:word (fst (s (S j))) (id (cell i))=StqWrite.cut (word st (id (dst x))) (rsAt) (rsLen)).
 { pose proof (Capture.capture _ _ _ G U _ _ _ (capture _ I)) as C. unfold Capture.sample in C. rewrite normal in C. exact C. }
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [L0 P]].
 pose proof (MatchDecodeBus.mask d st _ _ _ 165 _ _ _ L0 P F ltac:(lia) (B165.evaluate d st _ L0 V)) as M.
 rewrite A,M,(PclenFifoBus.cut _ (rsAt) (rsLen) r ltac:(lia) N),Z.add_comm.
 destruct (MatchDecodeBus.powered _);[rewrite and_iff_r by reflexivity|rewrite Z.bits_0;intuition discriminate].
 assert (B:Z.testbit (B165.val st (bus x)) (rsAt+r)=Z.testbit (word st (id (result x))) (rsAt+r)).
 { pose proof (B165.slice d st (bus x) 70 95 _ L0 V ltac:(lia) ltac:(lia) ltac:(cbn;lia) eq_refl) as D1.
   change (StqWrite.cut (B165.val st (bus x)) 70 95= StqWrite.cut (word st (id (result x))) 70 95) in D1.
   replace (rsAt+r) with (rsAt-70+r+70) by lia.
   rewrite <- ! (PclenFifoBus.cut _ 70 95 (rsAt-70+r) ltac:(lia) ltac:(lia)),D1;reflexivity. }
 destruct (row _ I) as [[X N0] _].
 pose proof (B165.evaluate d st _ L0 X) as T. rewrite N0 in T.
 rewrite B,(MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st L0 _ _ _ 165 _ _ _ _ _ _ D ltac:(lia)
   (tap_bit _ _ L0 _ _ _ E) (PhysicalPc.get d st L0 _ _ _ _ W) T)).
 unfold StqFastTypeAmoEdge.update. fold x. fold st. destruct (flag st (id (enable x)));reflexivity.
Qed.
End Key.
End NpcDeepStaTlbRsRow.
