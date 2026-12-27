From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutDest.
Import Frame.

From Huma Require Import HumaDutGprOrigin HumaDutGprOriginCert HumaDutRobFlags HumaDutRobMask.

From Huma Require Import HumaDutPrf.
From Huma Require Import HumaDutWbRobGeneration HumaDutWbRobRetained HumaDutRobDonePhysical.
From Huma Require Import HumaDutStqWrite HumaDutGprOrigin HumaDutGprLastOp HumaDutWbRobOrdinary
 HumaDutRobDonePort.
From Huma Require Import HumaDutGprOriginCert.
From Huma Require Import HumaDutPrf HumaDutRobFlags.

From Huma Require Import HumaDutRobDoneCursor HumaDutReclaim HumaDutRobMask.
From Huma Require Import HumaDutCsrPathMarkerReplay HumaDutCsrPathFreeClaim.
From Huma Require Import HumaDutStqFastTypeQBWakeStored HumaDutWbRobGeneration HumaDutStqFastTypeQBWakeDemand HumaDutStqFastTypeQBDTag HumaDutCsrPathCompletion HumaDutCsrPathIqRatWriter.
Module StqFastTypeQBWakeReplay.
Import WbRobRetained GprOriginCert.
Theorem absent init env s k i t m b :
 DutTrace.legal init env s (S k) -> (i<8)%nat -> (m<b<8)%nat ->
 WbRobGeneration.origin env s (S k) (RobPhysical.index (fst(s(S k))) i) t m ->
 let st:=fst(s(S k)) in CsrPathFreeClaim.alloc st i=true ->
 StqFastTypeQBWakeDemand.old (fst(s(S t))) (StqFastTypeQBWakeDemand.entry b)=false ->
 StqFastTypeQBDTag.tag s (S t) b<>Prf.preg st i.
Proof.
 intros L I T Orig st A D. apply andb_true_iff in A as [Y Fp]. apply negb_true_iff in Fp.
 pose proof (CsrPathMarkerReplay.nonmove _ _ _ _ _ L I Fp) as K.
 destruct (Frame.at_edge _ _ _ _ L) as [d O].
 pose proof Y as Y0. unfold st,Reclaim.enabled in Y. rewrite (RobFlags.evaluate d _ O _ _ I (RobFlags.checked _ I)),
   (RobMask.mask_bit d _ O _ I) in Y. unfold RobFlags.allowed in Y.
 rewrite !andb_true_iff,!negb_true_iff in Y. destruct Y as [[[[R W] E] N] U].
 apply Z.eqb_eq in W. apply Z.eqb_neq in U.
 assert (F:GprOrigin.get (GprOrigin.source s (S k) i) Permit=1 /\
   GprOrigin.get (GprOrigin.source s (S k) i) Suppress<>1).
 { rewrite <- (GprOrigin.read _ _ _ _ _ Permit L I),<- (GprOrigin.read _ _ _ _ _ Suppress L I).
   exact (conj W U). }
 clear W U. destruct F as [W U].
 set (n:=RobPhysical.index (fst(s (S k))) i).
 assert (B:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ (RobCursor.on_trace _ _ _ _ L) I)).
 assert (NZ:GprOrigin.source s (S k) i<>0) by (intro J;rewrite J in W;discriminate).

 pose proof (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ L Orig)) as A.
 pose proof (GprLastOp.allocated _ _ _ _ n t m L B A NZ) as Q.
 change (GprOrigin.source s (S k) i=WbRobOrdinary.packet s t m) in Q.
 rewrite Q in W. unfold CsrPathMarkerReplay.marker in K. rewrite Q in K.
 assert (Addr:StqWrite.cut (WbRobOrdinary.packet s t m) 174 6<>0).
 { change (GprOrigin.get (WbRobOrdinary.packet s t m) Address<>0).
   rewrite <-Q,<- (GprOrigin.read _ _ _ _ _ Address L I).
   change (Dest.dest st i<>0).
   pose proof (proj1 (CsrPathIqRatWriter.evidence _ _ _ _ _ L I Y0)) as X. fold st in X. lia. }
 pose proof (proj1 (proj1 A)) as J.
 rewrite (slot_tag d st i O (RobCursor.on_trace _ _ _ _ L) I). unfold st. rewrite
   (proj2 (WbRobGeneration.packet _ _ _ _ _ _ _ L Orig) (S k) ltac:(lia)).
 exact (StqFastTypeQBWakeStored.writer _ _ _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))
    T (proj1 (proj2 A)) W Addr K D).
Qed.
End StqFastTypeQBWakeReplay.
