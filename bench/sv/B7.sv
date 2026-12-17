// B7 — see ../SPEC.md
class C; rand bit [7:0] a [16];
  constraint c { foreach (a[i]) a[i] < 16; unique { a }; } endclass
module tb;
function automatic bit ok_b7(C o); bit [15:0] seen = 0;
  for (int i = 0; i < 16; i++) begin if (o.a[i] >= 16 || seen[o.a[i]]) return 0; seen[o.a[i]] = 1; end
  return 1; endfunction

  initial begin
    C o = new;
    int n = 0, fail = 0, ok = 0;
    real acc = 0; int hist [4] = '{0, 0, 0, 0};
    void'($value$plusargs("n=%d", n));
    o.srandom(12345);
    for (int k = 0; k < n; k++) begin
      if (!o.randomize() || !(ok_b7(o))) begin fail++; continue; end
      ok++; acc += real'((o.a[0] == 0));
      if (real'((o.a[0] == 0)) < 4) hist[int'((o.a[0] == 0))]++;
    end
    $display("RESULT n=%0d fail=%0d ok=%0d mean=%f h0=%0d h1=%0d h2=%0d h3=%0d", n, fail, ok, ok ? acc / ok : 0.0, hist[0], hist[1], hist[2], hist[3]);
    $finish;
  end
endmodule
