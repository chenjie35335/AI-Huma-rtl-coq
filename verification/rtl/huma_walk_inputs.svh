// Verification-only port. The 2 x (valid, address, raw data) tuple travels
// with the ITLB response even on a permission or page-table fault.
, input logic [129:0] huma_iwalk_response
