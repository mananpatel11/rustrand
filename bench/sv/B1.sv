// B1 — see ../SPEC.md
class C; rand bit s; rand bit [31:0] d;
  constraint c { s -> d == 0; } constraint o { solve s before d; } endclass
module tb;

  initial begin
    C o = new;
    int n = 0, fail = 0, ok = 0;
    real acc = 0; int hist [4] = '{0, 0, 0, 0};
    void'($value$plusargs("n=%d", n));
    o.srandom(12345);
    for (int k = 0; k < n; k++) begin
      if (!o.randomize() || !(!o.s || o.d == 0)) begin fail++; continue; end
      ok++; acc += real'(o.s);
      if (real'(o.s) < 4) hist[int'(o.s)]++;
    end
    $display("RESULT n=%0d fail=%0d ok=%0d mean=%f h0=%0d h1=%0d h2=%0d h3=%0d", n, fail, ok, ok ? acc / ok : 0.0, hist[0], hist[1], hist[2], hist[3]);
    $finish;
  end
endmodule
